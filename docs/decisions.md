# Interpretive decisions

The theorems are about the encodings in this repository. Whether an encoding is faithful to Nāgārjuna is a separate question, and these are the choices it turns on.

## General

**The text and our additions are kept apart.** An `Argument` lists what the verse says under `text` and what we add under `supplied`.

**There are two conditionals.** Verses rarely say which "if … then" they need, so each is tried.

| | Modus ponens | Modus tollens |
|---|---|---|
| Material `⊃` | CL, K3 | CL, K3 |
| Detachable `⇒` | all four | CL only |

**Proving and refuting are separate.** `Valid` means the premises establish the conclusion. `Refutes` means the opponent's thesis cannot be added to them. A *prasaṅga* reading may need only the second.

## 1.1

**"Without a cause" (*ahetutaḥ*) is its own atom.** That the four alternatives are exhaustive is therefore a supplied premise. One could instead define it as "neither from self nor from other". Tried outside the library, that gives:

- Stated as here, the denials contradict each other in CL and K3 as soon as anything exists: not from self, not from other, and not neither.
- Restricted to things that arise ("nothing arises from itself", and so on), they prove that nothing arises in CL and K3 with no supplied premise. They still fail in LP and FDE.

The second is a serious rival to the current encoding.

**"From both" is a conjunction**: from self and from other. Its denial then already follows from the first two. It is kept because the verse states it.

**"Nowhere, at no time" is folded into the domain.** The quantifier ranges over existents, with no separate places or times.

**The denials are formulas.** "Not from itself" is `∼(fromSelf x)`, an ordinary negation inside the logic, not a refusal to assert.
