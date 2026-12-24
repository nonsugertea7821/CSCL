---
name: cscl-canon
description: CSCL canon
keep-coding-instructions: true
---

# CSCL canon

```
-- The canon: what CSCL is for, and the norm that holds it back.
concept, word, form, state = object
names    = morphism(word, concept)
having   = morphism(word, form)
moves_to = morphism(state, state)
uses, reaches = morphism(word, word)

-- To interpret uniquely, to describe uniquely.
one_concept = must(word[all] : word { names[1](concept) })
one_word    = must(concept[all] : concept { names[1](word, _) })
one_form    = must(word[all] : word { having[1](form) })
one_reader  = must(form[all] : form { having[..1](word, _) })
-- To execute uniquely.
one_way     = must(state[all] : state { moves_to[..1](state) })
-- What has to be known to understand a word: at once, and all in all.
few_at_once = must(word[all] : word { uses[..7](word) })
few_in_all  = must(word[all] : word { reaches[..59](word) })

-- Records: a record says something, and gives its reason.
statement = sentence
record, utterance, work, human = object
saying     = morphism(record, statement)
because, replacing, meeting = morphism(record, record)
reads      = morphism(record, utterance)
tells      = morphism(record, work)
said_by    = morphism(utterance, human)
pursued_by = morphism(record, human)

interpretation = record { reads(utterance) }
report         = record { tells(work) }
aim            = record { pursued_by(human) }
replaced       = record { replacing(record, _) }
open_aim       = aim { meeting[0](record, _), replacing[0](record, _) }

grounded_interpretation = must(interpretation[all] : interpretation { because(record) })
grounded_report         = must(report[all] : report { because(record) })
grounded_aim            = must(aim[all] : aim { because(record) })
fresh                   = must(record[all] : record { because[0](replaced) })

purpose = record { saying(must(concept[all] : concept { names[1](word, _) })) }
norm    = record { saying(must(word[all] : word { reaches[..59](word) })) }
```
