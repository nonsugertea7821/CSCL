import Source.Namer
import Word.Test.OldNotation

/-! The same for concepts about strings, and what a later word must not do to the text of an earlier one. -/

set_option autoImplicit false

namespace Cscl.StringTextsReadBack

#dictionary "dict/ja.cscl"
#dictionary "Text/Test/words.ja.cscl"

given string "文字列" : List Char → Prop := fun _ => True
given sentence "文" : List Char → Prop := fun s => ∃ t, s = t ++ ['。']
given letter "字" : List Char → Prop := fun s => ∃ c, s = [c]
given space "空白" : List Char → Prop := fun s => s = [' ']
given part "の中にある" "の中にもない" turned "を含む" "も含まない" : List Char → List Char → Prop := fun a b => a <:+: b
given longer "より長い" "より長くもない" turned "より短い" "より短くもない" : List Char → List Char → Prop := fun a b => a.length > b.length
given reverse "を逆に読んだ" "を逆に読んでもいない" : List Char → List Char → Prop := fun a b => a = b.reverse

concept piece "断片" is string with part sentence, no space part it
concept unused is string with no part sentence
concept varied is string with least 2 letter part it
concept uniform is string with most 1 letter part it
concept palindrome "回文" is string with reverse itself
-- A palindrome is in itself, so this adds nothing to its genus.
/-- error: [FAIL] word:Cscl.StringTextsReadBack.inner / code:says_nothing -/
#guard_msgs in concept inner is palindrome with part palindrome
concept long is string with longer (sentence with no space part it)

relation together from piece to piece with sentence other, part from other, part to other
relation apart from piece to piece with no part from to, no part to from

/-- info: ある文の中にあるどの空白も含まない文字列 -/
#guard_msgs in #tell piece
/-- info: どの文の中にもない文字列 -/
#guard_msgs in #tell unused
/-- info: 少なくとも2つの字を含む文字列 -/
#guard_msgs in #tell varied
/-- info: 高々1つの字を含む文字列 -/
#guard_msgs in #tell uniform
/-- info: 自分を逆に読んだ文字列 -/
#guard_msgs in #tell palindrome
/-- info: ある「どの空白も含まない文」より長い文字列 -/
#guard_msgs in #tell long

/-! What each stands for, by unfolding alone. -/

example : piece = fun x => (string x ∧ ∃ y, part x y ∧ sentence y) ∧ ¬ ∃ y, part y x ∧ space y := rfl
example : varied = fun x => string x ∧ ∃ y z, ((part y x ∧ letter y) ∧ part z x ∧ letter z) ∧ y ≠ z := rfl
example : uniform = fun x => string x ∧ ∀ y z, part y x ∧ letter y → part z x ∧ letter z → y = z := rfl
example : palindrome = fun x => string x ∧ reverse x x := rfl
example : together = fun a b => (piece a ∧ piece b) ∧ ∃ o, (sentence o ∧ part a o) ∧ part b o := rfl

/-! Things that fall under a concept, proved. -/

example : palindrome "しんぶんし".toList := by unfold palindrome string reverse; decide
example : ¬ palindrome "しんぶん".toList := by unfold palindrome string reverse; decide

/-- info: [OK] readings:1 / word:Cscl.StringTextsReadBack.piece -/
#guard_msgs in #read "ある文の中にあるどの空白も含まない文字列"
/-- info: [OK] readings:1 / word:none -/
#guard_msgs in #read "ある断片を含む文"
/-- error: [FAIL] code:readings / count:0 -/
#guard_msgs in #read "断片を含む文"

/-- error: [FAIL] word:Cscl.StringTextsReadBack.token / code:same_content / as:Cscl.StringTextsReadBack.piece -/
#guard_msgs in concept token is string with no space part it, part sentence
/-- error: [FAIL] word:Cscl.StringTextsReadBack.shorter / code:turned_content / as:Cscl.StringTextsReadBack.longer -/
#guard_msgs in given shorter : List Char → List Char → Prop := fun a b => b.length > a.length
/-- error: [FAIL] word:Cscl.StringTextsReadBack.mixed / code:given_uses_words / words:[Cscl.StringTextsReadBack.piece] -/
#guard_msgs in given mixed : List Char → Prop := fun s => piece s ∧ s = ['a']
/-- error: [FAIL] word:Cscl.StringTextsReadBack.piece_sentence / code:text_made_of_other_texts / text:"断片文" -/
#guard_msgs in concept piece_sentence "断片文" is sentence with piece part it


/-! A later word must not give an earlier text a second reading. The first of the two is harmless alone. -/

given inside "文の中" : List Char → Prop := fun s => s = ['中']
/-- error: [FAIL] word:Cscl.StringTextsReadBack.located / code:breaks_earlier_word / of:Cscl.StringTextsReadBack.piece / code_there:readings / count:2 / text:"ある文の中にあるどの空白も含まない文字列" -/
#guard_msgs in given located "にある" "にもない" : List Char → List Char → Prop := fun a b => a.length = b.length
/-- error: [FAIL] word:Cscl.StringTextsReadBack.tail / code:breaks_earlier_word / of:Cscl.StringTextsReadBack.string / code_there:text_made_of_other_texts / text:"文字列" -/
#guard_msgs in given tail "字列" : List Char → Prop := fun s => s = ['列']

end Cscl.StringTextsReadBack
