import Source.Namer
import Word.Test.OldNotation

/-! A concept about numbers becomes one text, and that text is read back as the same concept. The messages are checked: a change of any is an error. -/

set_option autoImplicit false

namespace Cscl.NumberTextsReadBack

#dictionary "dict/ja.cscl"
#dictionary "Text/Test/words.ja.cscl"

given number "数" : Nat → Prop := fun _ => True
given after "より後の" "より後でもない" turned "より前の" "より前でもない" : Nat → Nat → Prop := fun a b => a > b
given divide "を割り切る" "を割り切らない" turned "で割り切れる" "で割り切れない" : Nat → Nat → Prop := fun a b => a ∣ b

concept first is number with no after number
concept later "後続" is number with after number
concept middle is later with after later
concept unit is number with no after (later with after later), after first
concept two is later with after later, most 1 after later
concept even is number with two divide it
concept small is number with most 1 after number
concept third is number with least 2 after number
concept early is number with most 2 after number
/-- error: [FAIL] word:Cscl.NumberTextsReadBack.self_after / code:never_holds -/
#guard_msgs in concept self_after is number with after itself

relation next from number to number with after from to, no after to from
relation share from later to later with divide other from, divide other to

/-- info: どの数より後でもない数 -/
#guard_msgs in #tell first
/-- info: ある数より後の数 -/
#guard_msgs in #tell later
/-- info: ある後続より後の後続 -/
#guard_msgs in #tell middle
/-- info: ある「ある後続より後の高々1つの後続より後の後続」で割り切れる数 -/
#guard_msgs in #tell even

/-- info: [OK] readings:1 / word:Cscl.NumberTextsReadBack.middle -/
#guard_msgs in #read "ある後続より後の後続"
/-- info: [OK] readings:1 / word:none -/
#guard_msgs in #read "ある後続より前の数"
/-- error: [FAIL] code:readings / count:0 -/
#guard_msgs in #read "後続より後の数"

/-- info: 少なくとも2つの数より後の数 -/
#guard_msgs in #tell third
/-- info: [OK] readings:1 / word:Cscl.NumberTextsReadBack.early -/
#guard_msgs in #read "高々2つの数より後の数"
/-- error: [FAIL] word:Cscl.NumberTextsReadBack.not_first / code:same_content / as:Cscl.NumberTextsReadBack.later -/
#guard_msgs in concept not_first is number with after number
/-- error: [FAIL] word:Cscl.NumberTextsReadBack.before / code:turned_content / as:Cscl.NumberTextsReadBack.after -/
#guard_msgs in given before : Nat → Nat → Prop := fun a b => b > a
/-- error: [FAIL] word:Cscl.NumberTextsReadBack.late_number / code:text_made_of_other_texts / text:"後続数" -/
#guard_msgs in concept late_number "後続数" is later with no after first
/-- error: [FAIL] word:Cscl.NumberTextsReadBack.hidden / code:given_uses_words / words:[Cscl.NumberTextsReadBack.later] -/
#guard_msgs in given hidden : Nat → Prop := fun n => later n ∧ n = 7

end Cscl.NumberTextsReadBack
