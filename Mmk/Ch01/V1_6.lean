import Mmk.Logic
import Mmk.Vocabulary

/-! # Verse 1.6 -/

namespace Mmk.Ch01

open Logic Atom

/--
> naivāsato naiva sataḥ pratyayo 'rthasya yujyate |
> asataḥ pratyayaḥ kasya sataś ca pratyayena kim ||

A condition makes sense neither for a thing that does not exist nor for one that does.
If the thing does not exist, what is the condition a condition of?
If it exists, what does it need a condition for?

Line one is the claim and line two gives the reasons, so the premises come from line two.
We read its first question as "of nothing": what does not exist has no condition.
We supply the premise that a thing exists or does not, and a reading of the second question:
what exists has no condition.
The conclusion, that nothing is a condition of anything, is also ours.
-/
@[simp] def v1_6 : Argument Atom where
  text _ := [⋀ c, ⋀ x, ∼(existent x) ⇒ ∼(conditionOf c x)]
  supplied _ := [
    ⋀ x, existent x ⋎ ∼(existent x),
    ⋀ c, ⋀ x, existent x ⇒ ∼(conditionOf c x)]
  conclusion _ := ⋀ c, ⋀ x, ∼(conditionOf c x)

namespace v1_6

/-- Valid in FDE, and so in all four logics by `Argument.Valid.mono`. -/
theorem valid_FDE : v1_6.Valid FDE := by sem; grind

/-- Without our reading of the second question, the argument fails even classically.
Countermodel: something exists and has a condition. -/
theorem without_reading : ¬ Argument.Valid
    { v1_6 with supplied := fun _ => [⋀ x, existent x ⋎ ∼(existent x)] } CL := by
  sem; exact ⟨Unit, fun b _ => b = true, by grind, by grind⟩

/-- Without "exists or does not", it is valid exactly where there are no gaps: in CL and LP.
Countermodel in K3 and FDE: whether something exists is a gap, and so is whether it has
a condition. -/
theorem without_exhaustiveness (L : Logic) : Argument.Valid
    { v1_6 with supplied := fun _ => [⋀ c, ⋀ x, existent x ⇒ ∼(conditionOf c x)] } L ↔
    ¬ L.gaps := by
  sem; exact ⟨fun h => by have := h Unit fun _ _ => False; simp_all, by grind⟩

/-- Line one alone, as two denials like those of 1.1, is enough exactly where there are
no gluts: in CL and K3.
Countermodel in LP and FDE: something both exists and does not, and has a condition. -/
theorem line_one (L : Logic) : Argument.Valid { v1_6 with
    text := fun _ => [
      ⋀ c, ⋀ x, ∼(conditionOf c x ⋏ ∼(existent x)),
      ⋀ c, ⋀ x, ∼(conditionOf c x ⋏ existent x)]
    supplied := fun _ => [] } L ↔ ¬ L.gluts := by
  sem; exact ⟨fun h => by simpa using h Unit fun b a => b = true ∨ a = existent (), by grind⟩

end v1_6

end Mmk.Ch01
