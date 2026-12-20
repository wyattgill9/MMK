import Mmk.Logic
import Mmk.Vocabulary

/-! # Chapter 1. *Pratyayaparīkṣā*: Examination of Conditions -/

namespace Mmk.Ch01

open Logic Atom Conditional

/--
> na svato nāpi parato na dvābhyāṃ nāpy ahetutaḥ |
> utpannā jātu vidyante bhāvāḥ kvacana ke cana ||

Nowhere and at no time is any existent found to have arisen
from itself, from another, from both, or without a cause.

Supplied: whatever arises does so in one of these four ways.
-/
@[simp] def v1_1 (c : Conditional) : Argument Atom where
  text _ := [
    ⋀ x, ∼(fromSelf x),
    ⋀ x, ∼(fromOther x),
    ⋀ x, ∼(fromSelf x ⋏ fromOther x),
    ⋀ x, ∼(causeless x)]
  supplied _ := [
    ⋀ x, c.of (arises x) (fromSelf x ⋎ fromOther x ⋎ fromSelf x ⋏ fromOther x ⋎ causeless x)]
  conclusion _ := ⋀ x, ∼(arises x)

/-- The opponent's thesis: something arises. -/
@[simp] def somethingArises : Sentence Atom := fun _ => ⋁ x, arises x

namespace v1_1

/-! ### Does it prove that nothing arises? -/

theorem material_K3 : (v1_1 material).Valid K3 := by sem; grind

theorem material_CL : (v1_1 material).Valid CL := material_K3.mono

/-- Countermodel: arising is true only, and everything else is both true and false. -/
theorem material_LP : ¬ (v1_1 material).Valid LP := by
  sem; exact ⟨Unit, fun b a => b = true ∨ a ≠ arises (), by grind, by grind⟩

theorem material_FDE : ¬ (v1_1 material).Valid FDE := fun h => material_LP h.mono

theorem detachable_CL : (v1_1 detachable).Valid CL := by sem; grind

/-- Countermodel: arising is neither true nor false, and the four alternatives are false. -/
theorem detachable_K3 : ¬ (v1_1 detachable).Valid K3 := by
  sem; exact ⟨Unit, fun b a => b = false ∧ a ≠ arises (), by grind, by grind⟩

/-- Countermodel: as for `material_LP`. -/
theorem detachable_LP : ¬ (v1_1 detachable).Valid LP := by
  sem; exact ⟨Unit, fun b a => b = true ∨ a ≠ arises (), by grind, by grind⟩

theorem detachable_FDE : ¬ (v1_1 detachable).Valid FDE := fun h => detachable_LP h.mono

/-! ### Does it refute the thesis that something arises? -/

theorem refutes_K3 (c : Conditional) : (v1_1 c).Refutes K3 somethingArises := by
  cases c <;> sem <;> grind

theorem refutes_CL (c : Conditional) : (v1_1 c).Refutes CL somethingArises :=
  (refutes_K3 c).mono

/-- Countermodel: everything is both true and false. -/
theorem refutes_LP (c : Conditional) : ¬ (v1_1 c).Refutes LP somethingArises := by
  cases c <;> sem <;> exact ⟨Unit, fun _ _ => True, by grind, by grind⟩

theorem refutes_FDE (c : Conditional) : ¬ (v1_1 c).Refutes FDE somethingArises :=
  fun h => refutes_LP c h.mono

/-! ### Are the premises consistent, and is the supplied one needed? -/

/-- The premises are classically consistent, so the results above are not empty.
Model: something exists, and nothing is true of it. -/
theorem premises_consistent (c : Conditional) : Consistent CL (v1_1 c).premises := by
  cases c <;> sem <;> exact ⟨Unit, fun b _ => b = false, by grind, by grind⟩

/-- It is needed, even classically. Countermodel: something arises, in none of the four ways. -/
theorem text_alone (c : Conditional) : ¬ Entails CL (v1_1 c).text (v1_1 c).conclusion := by
  sem; exact ⟨Unit, fun b a => b = true ↔ a = arises (), by grind, by grind⟩

end v1_1

end Mmk.Ch01
