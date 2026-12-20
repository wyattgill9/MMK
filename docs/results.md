# Results

Each cell names the theorem that proves it. CL is classical logic, K3 allows gaps, LP allows gluts, and FDE allows both.

## 1.1: nothing arises from itself, another, both, or without a cause

Theorems are in the namespace `Mmk.Ch01.v1_1` ([Ch01.lean](../Mmk/Ch01.lean)).

| | CL | K3 | LP | FDE |
|---|---|---|---|---|
| **Proves "nothing arises"**, material conditional | valid<br>`material_CL` | valid<br>`material_K3` | invalid<br>`material_LP` | invalid<br>`material_FDE` |
| **Proves "nothing arises"**, detachable conditional | valid<br>`detachable_CL` | invalid<br>`detachable_K3` | invalid<br>`detachable_LP` | invalid<br>`detachable_FDE` |
| **Refutes "something arises"**, either conditional | yes<br>`refutes_CL` | yes<br>`refutes_K3` | no<br>`refutes_LP` | no<br>`refutes_FDE` |

- **Refuting is not always proving the negation.** In K3 with the detachable conditional, the argument rules out "something arises" without establishing "nothing arises".
- **Gluts block the argument.** If a claim can be both true and false, denying all four alternatives does not exclude any of them. Changing the conditional does not help.
- **The text needs a supplied premise.** Without "whatever arises does so in one of these four ways", the conclusion does not follow even in CL (`text_alone`).
- **The result is not empty.** The premises are consistent, even in CL (`premises_consistent`).

## Open

1.2 to 1.14.
