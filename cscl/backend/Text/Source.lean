import Lean

/-! The notation: what stands in a source, told by its marks and not by its words, so that it cannot be taken for a natural language.
`=` gives a name; `{ }` holds differentiae, all of which hold; `( )` holds what a word is applied to, `_` there is the thing itself; `[ ]` holds
how many; `:` says that what is on its left is what is on its right. No word is known here. Which are reserved is settled by the
dictionary alone: those it ties to words of Lean (`object`, `must`, `all` and the others). No domain can give one of them another meaning. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

declare_syntax_cat shape_con (behavior := both)
declare_syntax_cat shape_dif (behavior := both)
declare_syntax_cat shape_end (behavior := both)
declare_syntax_cat shape_said (behavior := both)
declare_syntax_cat shape_stmt (behavior := both)

syntax shapeRange := "§open_count" (num)? ("§up_to" (num)?)? "§close_count"
syntax shapeAll := atomic("§open_count" ident "§close_count")
syntax ident ("§open_differentia" sepBy1(shape_dif, "§and") "§close_differentia")? : shape_con
/-- How much of the left side is meant has to be written: `[all]` or `[1..]`. -/
syntax (name := shapePlain) shape_con (shapeAll <|> shapeRange)? "§is" shape_con : shape_said
syntax (name := shapeNot) shape_con (shapeAll <|> shapeRange)? "§is" ident "§open_ends" shape_con "§close_ends" : shape_said
syntax (name := shapeMust) ident "§open_ends" shape_said "§close_ends" : shape_said
/-- What a morphism is applied to: the thing itself, a number, a concept, or a sentence, which is spoken of and not claimed. -/
syntax (name := endSelf) "§itself" : shape_end
/-- The nearest thing of that kind spoken of outside. -/
syntax (name := endOuter) "§itself" ident : shape_end
syntax (name := endNum) num : shape_end
syntax (name := endCon) shape_con : shape_end
syntax (name := endSaid) shape_said : shape_end
/-- `f(b)` is short for `f(_, b)`; in `f(b, _)` the thing stands at the other end. -/
syntax (name := shapeDif) ident (shapeRange)? "§open_ends" sepBy1(shape_end, "§and") "§close_ends" : shape_dif

/-- Names for a word that is tied to Lean: `a, b = object`. One name for a word of the source is a definition. -/
syntax (name := shapeNames) (priority := high) sepBy1(ident, "§and") "§names" ident : shape_stmt
/-- What is outside Lean is a category of its own: here some of its morphisms are named, with their ends. -/
syntax (name := shapeMorphism) (priority := high) sepBy1(ident, "§and") "§names" ident "§open_ends" ident "§and" ident "§close_ends" : shape_stmt
syntax (name := shapeClaim) ident "§names" shape_said : shape_stmt
syntax (name := shapeDef) ident "§names" shape_con : shape_stmt

/-- A file that was read: the words declared in it, and the sentences that are claimed in it. -/
structure Source where
  name : String
  declares : Array Name
  claims : Array Name

end Cscl
