/-!
# Vocabulary

Atoms are uninterpreted. A reading of a term is whatever premises an argument supplies about it.
-/

namespace Mmk

inductive Atom (D : Type) where
  /-- *utpanna*: `x` has arisen. -/
  | arises (x : D)
  /-- *svataḥ*: from itself. -/
  | fromSelf (x : D)
  /-- *parataḥ*: from another. -/
  | fromOther (x : D)
  /-- *ahetutaḥ*: without a cause. -/
  | causeless (x : D)
  /-- *sat*: `x` exists. -/
  | existent (x : D)
  /-- *pratyaya*: `c` is a condition of `x`. -/
  | conditionOf (c x : D)

end Mmk
