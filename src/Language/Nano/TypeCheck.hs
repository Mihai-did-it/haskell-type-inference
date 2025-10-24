{-# LANGUAGE FlexibleInstances, OverloadedStrings, BangPatterns #-}
{-# LANGUAGE InstanceSigs #-}

module Language.Nano.TypeCheck where

import Language.Nano.Types
import Language.Nano.Parser

import qualified Data.List as L
import           Text.Printf (printf)  
import           Control.Exception (throw)

--------------------------------------------------------------------------------
typeOfFile :: FilePath -> IO Type
typeOfFile f = parseFile f >>= typeOfExpr

typeOfString :: String -> IO Type
typeOfString s = typeOfExpr (parseString s)

typeOfExpr :: Expr -> IO Type
typeOfExpr e = do
  let (!st, t) = infer initInferState preludeTypes e
  return t

--------------------------------------------------------------------------------
-- Problem 1: Warm-up
--------------------------------------------------------------------------------

-- | Things that have free type variables
class HasTVars a where
  freeTVars :: a -> [TId]

-- | Remove duplicates while preserving order
nubOrd :: Eq a => [a] -> [a]
nubOrd = L.nubBy (==)

-- | Type variables of a type
instance HasTVars Type where
  freeTVars :: Type -> [TId]
  freeTVars TInt         = []
  freeTVars TBool        = []
  freeTVars (t1 :=> t2)  = nubOrd (freeTVars t1 ++ freeTVars t2)
  freeTVars (TVar a)     = [a]
  freeTVars (TList t)    = freeTVars t

-- | Free type variables of a poly-type (remove forall-bound vars)
instance HasTVars Poly where
  freeTVars :: Poly -> [TId]
  freeTVars (Mono t) = freeTVars t
  freeTVars (Forall a p) = filter (/= a) (freeTVars p)

-- | Free type variables of a type environment
instance HasTVars TypeEnv where
  freeTVars :: TypeEnv -> [TId]
  freeTVars gamma = nubOrd (concat [freeTVars s | (_, s) <- gamma])

-- | Look up a variable in a type environment
lookupVarType :: Id -> TypeEnv -> Poly
lookupVarType x ((y, s) : gamma)
  | x == y    = s
  | otherwise = lookupVarType x gamma
lookupVarType x [] = throw (Error ("unbound variable: " ++ x))

-- | Extend a type environment with a new binding
extendTypeEnv :: Id -> Poly -> TypeEnv -> TypeEnv
extendTypeEnv x s gamma = (x,s) : gamma  

-- | Look up a type variable in a substitution;
--   if not present, return the variable unchanged
lookupTVar :: TId -> Subst -> Type
lookupTVar a [] = TVar a
lookupTVar a ((x,t):sub)
  | a == x    = t
  | otherwise = lookupTVar a sub

-- | Remove a type variable from a substitution
removeTVar :: TId -> Subst -> Subst
removeTVar a sub = [(x,t) | (x,t) <- sub, x /= a]

-- | Things to which type substitutions can be applied
class Substitutable a where
  apply :: Subst -> a -> a
  
-- | Apply substitution to type
instance Substitutable Type where  
  apply :: Subst -> Type -> Type
  apply sub TInt        = TInt
  apply sub TBool       = TBool
  apply sub (TVar a)    =
    let t = lookupTVar a sub
    in case t of
         TVar b | b == a -> TVar a
         _               -> apply sub t
  apply sub (t1 :=> t2) = (apply sub t1) :=> (apply sub t2)
  apply sub (TList t)   = TList (apply sub t)

-- | Apply substitution to poly-type
instance Substitutable Poly where    
  apply :: Subst -> Poly -> Poly
  apply sub (Mono t) = Mono (apply sub t)
  apply sub (Forall a p) =
    let sub' = removeTVar a sub
    in Forall a (apply sub' p)

-- | Apply substitution to (all poly-types in) another substitution
instance Substitutable Subst where  
  apply :: Subst -> Subst -> Subst
  apply sub to = [(x, apply sub t) | (x,t) <- to]

-- | Apply substitution to a type environment
instance Substitutable TypeEnv where  
  apply :: Subst -> TypeEnv -> TypeEnv
  apply sub gamma = [(x, apply sub s) | (x,s) <- gamma]
      
-- | Extend substitution with a new type assignment
extendSubst :: Subst -> TId -> Type -> Subst
extendSubst sub a t =
  let t'   = apply sub t
      sub' = [(x, apply [(a,t')] u) | (x,u) <- sub]
  in (a, t') : sub'

--------------------------------------------------------------------------------
-- Problem 2: Unification
--------------------------------------------------------------------------------
      
-- | State of the type inference algorithm      
data InferState = InferState { 
    stSub :: Subst -- ^ current substitution
  , stCnt :: Int   -- ^ number of fresh type variables generated so far
} deriving (Eq,Show)

-- | Initial state: empty substitution; 0 type variables
initInferState = InferState [] 0

-- | Fresh type variable number n
freshTV n = TVar ("a" ++ show n)
    
-- | Extend the current substitution of a state with a new type assignment   
extendState :: InferState -> TId -> Type -> InferState
extendState (InferState sub n) a t = InferState (extendSubst sub a t) n

-- | Unify a type variable with a type; 
--   if successful return an updated state, otherwise throw an error
unifyTVar :: InferState -> TId -> Type -> InferState
unifyTVar st a t
  | t == TVar a = st
  | a `elem` freeTVars t = throw (Error (printf "type error: cannot unify %s and %s (occurs check)" a (show t)))
  | otherwise = extendState st a t
    
-- | Unify two types;
--   if successful return an updated state, otherwise throw an error
unify state type1 type2 =
  if type1 == type2 then
    state
  else
    case (type1, type2) of
      (TVar a, t2) ->
        let newState = unifyTVar state a t2
        in newState
      (t1, TVar b) ->
        let newState = unifyTVar state b t1
        in newState
      (t1a :=> t1b, t2a :=> t2b) ->
        let stateAfterFirst = unify state t1a t2a
            subAppliedState = apply (stSub stateAfterFirst) t1b
            resultState = unify stateAfterFirst subAppliedState (apply (stSub stateAfterFirst) t2b)
        in resultState
      (TList x, TList y) ->
        let newState = unify state x y
        in newState
      (TInt, TInt) -> error "should have matched equal case above"
      (TBool, TBool) -> error "should have matched equal case above"
      (TInt, t2) -> 
        let errorMessage = printf "type error: cannot unify Int and %s" (show t2)
        in throw (Error errorMessage)
      (TBool, t2) -> 
        let errorMessage = printf "type error: cannot unify Bool and %s" (show t2)
        in throw (Error errorMessage)
      (TList x, t2) -> 
        let errorMessage = printf "type error: cannot unify [%s] and %s" (show x) (show t2)
        in throw (Error errorMessage)
      (t1, t2) -> 
        let errorMessage = printf "type error: cannot unify %s and %s" (show t1) (show t2)
        in throw (Error errorMessage)


--------------------------------------------------------------------------------
-- Problem 3: Type Inference
--------------------------------------------------------------------------------    


infer :: InferState -> TypeEnv -> Expr -> (InferState, Type)
infer state gamma expr =
  case expr of
    EInt _ -> 
      let result = (state, TInt)
      in result
    EBool _ -> 
      let result = (state, TBool)
      in result
    EVar x ->
      let polyType = lookupVarType x gamma
          (newCount, instType) = instantiate (stCnt state) polyType
          newState = InferState (stSub state) newCount
          result = (newState, instType)
      in result
    ELam x body ->
      let freshVar = freshTV (stCnt state)
          updatedState = InferState (stSub state) (stCnt state + 1)
          extendedEnv = extendTypeEnv x (Mono freshVar) gamma
          (newState, bodyType) = infer updatedState extendedEnv body
          finalType = freshVar :=> bodyType
          result = (newState, finalType)
      in result
    EApp e1 e2 ->
      let (stateAfterE1, funcType) = infer state gamma e1
          (stateAfterE2, argType) = infer stateAfterE1 gamma e2
          freshVar = freshTV (stCnt stateAfterE2)
          stateWithFreshVar = InferState (stSub stateAfterE2) (stCnt stateAfterE2 + 1)
          unifiedState = unify stateWithFreshVar (apply (stSub stateWithFreshVar) funcType) (argType :=> freshVar)
          appliedType = apply (stSub unifiedState) freshVar
          result = (unifiedState, appliedType)
      in result
    ELet x e1 e2 ->
      let freshVar = freshTV (stCnt state)
          updatedState = InferState (stSub state) (stCnt state + 1)
          extendedEnv = extendTypeEnv x (Mono freshVar) gamma
          (stateAfterE1, typeOfE1) = infer updatedState extendedEnv e1
          unifiedState = unify stateAfterE1 (apply (stSub stateAfterE1) freshVar) (apply (stSub stateAfterE1) typeOfE1)
          generalizedType = generalize (apply (stSub unifiedState) gamma) (apply (stSub unifiedState) typeOfE1)
          finalEnv = extendTypeEnv x generalizedType gamma
          (stateAfterE2, typeOfE2) = infer unifiedState finalEnv e2
          result = (stateAfterE2, typeOfE2)
      in result
    EBin op e1 e2 ->
      let appExpr = EApp (EApp (EVar (show op)) e1) e2
          result = infer state gamma appExpr
      in result
    EIf cond e1 e2 ->
      let appExpr = EApp (EApp (EApp (EVar "if") cond) e1) e2
          result = infer state gamma appExpr
      in result
    ENil ->
      let result = infer state gamma (EVar "[]")
      in result

-- | Generalize type variables inside a type
generalize :: TypeEnv -> Type -> Poly
generalize gamma t =
  let ft  = freeTVars t
      fg  = freeTVars gamma
      vars = filter (`notElem` fg) ft
  in foldr Forall (Mono t) vars

-- | Instantiate a polymorphic type into a mono-type with fresh type variables
instantiate :: Int -> Poly -> (Int, Type)
instantiate n s = helper n [] s
  where
    helper :: Int -> Subst -> Poly -> (Int, Type)
    helper n sub (Mono t)     = (n, apply sub t)
    helper n sub (Forall a s) = helper (n + 1) ((a, freshTV n):sub) s
      
-- | Types of built-in operators and functions   
preludeTypes :: TypeEnv
preludeTypes =
  [ ("+",    Mono (TInt :=> TInt :=> TInt))
  , ("-",    Mono (TInt :=> TInt :=> TInt))
  , ("*",    Mono (TInt :=> TInt :=> TInt))
  , ("/",    Mono (TInt :=> TInt :=> TInt))
  , ("==",   Forall "a" (Mono (TVar "a" :=> TVar "a" :=> TBool)))
  , ("!=",   Forall "a" (Mono (TVar "a" :=> TVar "a" :=> TBool)))
  , ("<",    Mono (TInt :=> TInt :=> TBool))
  , ("<=",   Mono (TInt :=> TInt :=> TBool))
  , ("&&",   Mono (TBool :=> TBool :=> TBool))
  , ("||",   Mono (TBool :=> TBool :=> TBool))
  , ("if",   Forall "a" (Mono (TBool :=> TVar "a" :=> TVar "a" :=> TVar "a")))
  , ("[]",   Forall "a" (Mono (TList (TVar "a"))))
  , (":",    Forall "a" (Mono (TVar "a" :=> TList (TVar "a") :=> TList (TVar "a"))))
  , ("head", Forall "a" (Mono (TList (TVar "a") :=> TVar "a")))
  , ("tail", Forall "a" (Mono (TList (TVar "a") :=> TList (TVar "a"))))

  , ("map", Forall "a" (Forall "b" (Mono ((TVar "a" :=> TVar "b") :=> TList (TVar "a") :=> TList (TVar "b")))))
  , ("foldr", Forall "a" (Forall "b" (Mono ((TVar "a" :=> TVar "b" :=> TVar "b") 
                                      :=> TVar "b" :=> TList (TVar "a") :=> TVar "b"))))
  ]