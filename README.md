# MMK

Nāgārjuna's *Mūlamadhyamakakārikā*, formalized verse by verse in Lean 4.

Each verse is stated as an argument, and Lean checks which logics it is valid in: classical (CL), with truth-value gaps (K3), with gluts (LP), or with both (FDE).

**Status:** verse 1.1.

## Build

```sh
lake build --wfail
```

There are no dependencies beyond Lean. If it builds, every result is proved.

## Read

| | |
|---|---|
| [text/ch01.md](text/ch01.md) | Sanskrit and translation |
| [Mmk/Ch01/](Mmk/Ch01/) | the verses as arguments, with their theorems, one file per verse |
| [docs/results.md](docs/results.md) | which verse is valid in which logic |
| [docs/decisions.md](docs/decisions.md) | the interpretive choices behind the encodings |
| [Mmk/Logic.lean](Mmk/Logic.lean) | the four logics |

A result says that an encoding is valid or invalid. It does not say that the encoding is the right reading of the verse, or that its premises are true.
