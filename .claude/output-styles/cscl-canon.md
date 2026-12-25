---
name: cscl-canon
description: CSCL canon
keep-coding-instructions: true
---

# CSCL canon

```
concept, word, form, state, change, input = object
names    = morphism(word, concept)
having   = morphism(word, form)
starts_at, ends_at = morphism(change, state)
depends_on = morphism(change, input)
uses, reaches = morphism(word, word)

one_concept = must(word[all] : word { names[1](concept) })
one_word    = must(concept[all] : concept { names[1](word, _) })
one_form    = must(word[all] : word { having[1](form) })
one_reader  = must(form[all] : form { having[..1](word, _) })
one_change  = must(change[all] : change { starts_at[1](_, state), ends_at[1](_, state), depends_on[1](_, input) })
one_way     = must(state[all] : state { starts_at[0](change { depends_on(_, input { depends_on[2..](change { starts_at(_, _state) }, _) }) }, _) })
few_at_once = must(word[all] : word { uses[..7](word) })
few_in_all  = must(word[all] : word { reaches[..59](word) })

statement = sentence
record, fact, work, human, domain = object
saying     = morphism(record, statement)
because, replacing, meeting = morphism(record, record)
reads      = morphism(record, fact)
tells      = morphism(record, work)
spans      = morphism(record, domain)
said_by    = morphism(fact, human)
pursued_by = morphism(record, human)

utterance      = fact { said_by(human) }
interpretation = record { reads(fact), spans[2..](_, domain) }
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
