# MMK

Nāgārjuna's *Mūlamadhyamakakārikā*, formalized verse by verse in Lean 4.

Each verse is stated as an argument, and Lean checks which logics it is valid in: classical (CL), with truth-value gaps (K3), with gluts (LP), or with both (FDE).

**Status:** verses 1.1 and 1.6.

- [text/ch01.md](text/ch01.md): Sanskrit and translation
- [Mmk/Ch01/](Mmk/Ch01/): the verses as arguments, one file each
- [docs/ch01.md](docs/ch01.md): results, and the choices behind them

## Build

```sh
lake build --wfail
```

There are no dependencies beyond Lean. If it builds, every result is proved.

A result says that an encoding is valid or invalid. It does not say that the encoding is the right reading of the verse, or that its premises are true.
