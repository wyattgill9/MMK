import Mmk.Logic
import Mmk.Vocabulary

/-! # Verse 1.1 -/

namespace Mmk.Ch01

open Logic Atom

/-- From itself, from another, from both, or without a cause. -/
@[simp] def fourWays {D : Type} (x : D) : Formula D Atom :=
  fromSelf x ⋎ fromOther x ⋎ fromSelf x ⋏ fromOther x ⋎ causeless x

/--
> na svato nāpi parato na dvābhyāṃ nāpy ahetutaḥ |
> utpannā jātu vidyante bhāvāḥ kvacana ke cana ||

Nowhere and at no time is any existent found to have arisen
from itself, from another, from both, or without a cause.

We supply the premise that whatever arises does so in one of the four ways.
The conclusion, that nothing arises, is also ours: the verse stops at the denials.
-/
@[simp] def v1_1 : Argument Atom where
  text _ := [
    ⋀ x, ∼(arises x ⋏ fromSelf x),
    ⋀ x, ∼(arises x ⋏ fromOther x),
    ⋀ x, ∼(arises x ⋏ fromSelf x ⋏ fromOther x),
    ⋀ x, ∼(arises x ⋏ causeless x)]
  supplied _ := [⋀ x, arises x ⇒ fourWays x]
  conclusion _ := ⋀ x, ∼(arises x)

namespace v1_1

/-- Valid in FDE, and so in all four logics by `Argument.Valid.mono`. -/
theorem valid_FDE : v1_1.Valid FDE := by sem; grind

/-- The denials alone are not enough, even classically.
Countermodel: something arises, in none of the four ways. -/
theorem text_alone : ¬ Argument.Valid { v1_1 with supplied := fun _ => [] } CL := by
  sem; exact ⟨Unit, fun b a => b = true ↔ a = arises (), by grind, by grind⟩

/-- In LP the premises leave room for "something arises" exactly when some arising is a glut.
`G` says which arisings are both true and false. -/
theorem somethingArises_LP {D : Type} (G : D → Prop) :
    (∃ v, LP.Admits v ∧ (∀ p ∈ (⋁ x, arises x) :: v1_1.premises D, p.eval v true) ∧
      ∀ d, G d ↔ v true (arises d) ∧ v false (arises d)) ↔ ∃ d, G d := by
  constructor
  · intro ⟨v, hv, hp, hG⟩
    have ⟨d, hd⟩ := hp _ (.head _)
    have denied := (valid_FDE.mono : v1_1.Valid LP) D v hv fun p h => hp p (.tail _ h)
    exact ⟨d, (hG d).2 ⟨hd, denied d⟩⟩
  · intro h
    refine ⟨fun b a => match a with
      | arises d => b = false ∨ G d
      | fromSelf _ => b = true
      | _ => b = false, ?_⟩
    sem; grind

/-- With the material conditional, `∼(p ⋏ ∼q)`, the argument fails in LP.
Countermodel: arising is true only, and everything else is both true and false. -/
theorem material_LP : ¬ Argument.Valid
    { v1_1 with supplied := fun _ => [⋀ x, ∼(arises x ⋏ ∼(fourWays x))] } LP := by
  sem; exact ⟨Unit, fun b a => b = true ∨ a ≠ arises (), by grind, by grind⟩

end v1_1

end Mmk.Ch01
