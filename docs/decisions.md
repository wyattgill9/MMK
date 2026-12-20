# Interpretive decisions

The theorems are about the encodings in this repository. Whether an encoding is faithful to Nāgārjuna is a separate question, and these are the choices it turns on.

## General

**The text and our additions are kept apart.** An `Argument` lists what the verse says under `text` and the premises we add under `supplied`. A `conclusion` may also be ours, and its docstring says so when it is.

**Proving and refuting are separate.** `Valid` means the premises establish the conclusion. `Refutes` means the opponent's thesis cannot be added to them. Neither guarantees the other in every logic. Where gluts are allowed nothing is ever refuted, so there we ask for the minimal glut sets.

### The three conditionals

Verses rarely say which "if … then" they need, so each is tried.

| | Told true when | Told false when |
|---|---|---|
| Material `p ⊃ q` | `p` is told false, or `q` is told true | `p` is told true and `q` is told false |
| Non-contraposing `p ⇒ q` | if `p` is told true, so is `q` | the same |
| Contraposing `p ⟶ q` | if `p` is told true, so is `q`; and if `q` is told false, so is `p` | the same |

**Why these truth conditions.**

- *Material* is `∼(p ⋏ ∼q)`, so it adds nothing to negation and conjunction.
- *Non-contraposing* asks only that truth be preserved. That is exactly what modus ponens needs.
- *Contraposing* asks also that falsity be preserved backwards. That is exactly what modus tollens needs. It is defined as `(p ⇒ q) ⋏ (∼q ⇒ ∼p)`, which is RM3's conditional in LP and Łukasiewicz's in K3. Defining it this way gives one conditional for all four logics, where RM3's own covers only LP's three values.

**Why this falsity condition.** A conditional is told false by a counterexample: `p` told true and `q` told false. All three share it, so they differ only in what makes them true. It also keeps each logic intact: no formula has a glut in K3 or a gap in LP unless some atom does. The results for 1.1 do not depend on it, because 1.1 asserts its conditional and never denies it.

| | Modus ponens | Modus tollens |
|---|---|---|
| Material `⊃` | CL, K3 | CL, K3 |
| Non-contraposing `⇒` | all four | CL only |
| Contraposing `⟶` | all four | all four |

## 1.1

**"Nothing arises" is an added conclusion.** The verse denies four ways of having arisen and stops there. That nothing arises at all is our inference from it, as is the thesis it is tested against, "something arises".

**"Arisen" (*utpannāḥ*) is inside each denial.** "Not arisen from itself" is `∼(arises x ⋏ fromSelf x)`, not `∼(fromSelf x)`. The verse denies that things have *arisen* from themselves, not that "from itself" is true of nothing.

**"Is found" (*vidyante*) is dropped.** The verse says that no existents *are found* to have arisen in these ways. We encode only that they have not arisen in these ways. A reading on which not being found differs from not being so would need an operator for it.

**"Nowhere, at no time" is folded into the domain.** The quantifier ranges over existents, with no separate places or times.

**The denials are formulas.** Each is an ordinary negation inside the logic, not a refusal to assert.

**"From both" is redundant, twice over.** It is the conjunction of "from self" and "from other".

- *As a denial*, it follows from the denial of either one, in all four logics.
- *As a supplied disjunct*, it adds nothing: the disjunction is told true, and told false, in the same cases without it.

It is kept because the verse states it.

**"Without a cause" (*ahetutaḥ*) is its own atom.** That the four alternatives are exhaustive is therefore a supplied premise.

### The rival encoding

One could instead define "without a cause" as "neither from self nor from other". The fourth denial becomes `∼(arises x ⋏ ∼(fromSelf x) ⋏ ∼(fromOther x))`. Theorems are in the namespace `Mmk.Ch01.rival` ([V1_1.lean](../Mmk/Ch01/V1_1.lean)).

| Does it prove "nothing arises"? | CL | K3 | LP | FDE |
|---|---|---|---|---|
| Denials alone, no conditional | valid<br>`text_alone_CL` | valid<br>`text_alone_K3` | invalid<br>`text_alone_LP` | invalid<br>`text_alone_FDE` |
| With exhaustiveness, material `⊃` | valid<br>`valid_CL` | valid<br>`valid_K3` | invalid<br>`others_LP` | invalid<br>`others_FDE` |
| With exhaustiveness, non-contraposing `⇒` | valid<br>`valid_CL` | valid<br>`valid_K3` | invalid<br>`others_LP` | invalid<br>`others_FDE` |
| With exhaustiveness, contraposing `⟶` | valid<br>`valid_CL` | valid<br>`valid_K3` | valid<br>`contraposing_LP` | valid<br>`contraposing_FDE` |

In CL and K3 the rival needs no supplied premise, so the choice of conditional does not arise. In LP and FDE it needs the premise, with the contraposing conditional. We keep the atom so that exhaustiveness is a visible premise and not part of a definition.
