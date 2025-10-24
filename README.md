# Haskell Type Inference

This project builds a type inference and checking system in Haskell.  
It takes expressions written in a small functional language and figures out their types automatically, similar to how Haskell’s own compiler does static type checking.

## What It Does
The interpreter walks through an abstract syntax tree (AST) and assigns types to expressions using inference rules.  
It can detect type errors, apply substitutions, and unify type variables.  
Essentially, it makes sure that all operations and functions make sense according to their types.

## Main Components
- **Types.hs** – defines the core data structures for types, expressions, and substitutions.  
- **TypeCheck.hs** – implements the inference and unification logic.  
- **Parser.hs** – parses the input code into an AST.  
- **Eval.hs** – evaluates expressions once they pass type checking.

## Features
- Static type checking  
- Type inference for variables and lambda expressions  
- Unification of type variables  
- Detection of mismatched or ambiguous types  
- Support for polymorphic functions and nested scopes

## Build & Run
Build with Stack:
```bash
stack build
stack run