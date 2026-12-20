# Results

Each cell names the theorem that proves it. CL is classical logic, K3 allows gaps, LP allows gluts, and FDE allows both.

## 1.1: nothing arises from itself, another, both, or without a cause

Theorems are in the namespace `Mmk.Ch01.v1_1` ([V1_1.lean](../Mmk/Ch01/V1_1.lean)).

### Does it prove "nothing arises"?

| Conditional | CL | K3 | LP | FDE |
|---|---|---|---|---|
| Material `⊃` | valid<br>`material_CL` | valid<br>`material_K3` | invalid<br>`material_LP` | invalid<br>`material_FDE` |
| Non-contraposing `⇒` | valid<br>`nonContraposing_CL` | invalid<br>`nonContraposing_K3` | invalid<br>`nonContraposing_LP` | invalid<br>`nonContraposing_FDE` |
| Contraposing `⟶` | valid<br>`contraposing_CL` | valid<br>`contraposing_K3` | valid<br>`contraposing_LP` | valid<br>`contraposing_FDE` |

### Does it refute "something arises"?

In CL and K3, yes. In LP and FDE the cell gives the minimal glut sets: the smallest sets of atoms that must be both true and false for the premises and "something arises" to hold together. Here `d` is any one thing.

| Conditional | CL | K3 | LP and FDE |
|---|---|---|---|
| Material `⊃` | yes<br>`refutes_CL` | yes<br>`refutes_K3` | any one of `{arises d}`, `{fromSelf d}`, `{fromOther d}`, `{causeless d}`<br>`gluts_others` |
| Non-contraposing `⇒` | yes<br>`refutes_CL` | yes<br>`refutes_K3` | the same four<br>`gluts_others` |
| Contraposing `⟶` | yes<br>`refutes_CL` | yes<br>`refutes_K3` | only `{arises d}`<br>`gluts_contraposing` |

### Notes

- **Plain `Refutes` is always "no" in LP and FDE**, for any argument and any thesis (`Argument.not_refutes`). Making every atom both true and false makes every formula true. That is why those cells give glut sets instead.
- **The conditional decides the LP and FDE results.** With the contraposing conditional, 1.1 is valid in all four logics.
- **The invalid K3 cell comes from the conditional too.** The non-contraposing conditional does not support modus tollens there.
- **In LP and FDE, proving is not refuting.** With the contraposing conditional, 1.1 proves "nothing arises", yet "something arises" can still be added if the arising of some thing is a glut.
- **The supplied premise is needed only when "causeless" is its own atom.** With that encoding, the denials alone do not give the conclusion even in CL (`text_alone`). If it is defined as "neither from self nor from other", they do in CL and K3 (`rival.text_alone_K3`). See [decisions.md](decisions.md).
- **The results are not empty.** The premises are consistent in CL over a non-empty domain (`premises_consistent`).

## Open

1.2 to 1.14.
