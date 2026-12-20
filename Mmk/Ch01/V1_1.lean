import Mmk.Logic
import Mmk.Vocabulary

/-! # Verse 1.1 -/

namespace Mmk.Ch01

open Logic Atom Conditional

/-- Our conclusion to 1.1. The verse itself stops at the four denials. -/
@[simp] def nothingArises : Sentence Atom := fun _ => ⋀ x, ∼(arises x)

/-- The opponent's thesis. -/
@[simp] def somethingArises : Sentence Atom := fun _ => ⋁ x, arises x

/--
> na svato nāpi parato na dvābhyāṃ nāpy ahetutaḥ |
> utpannā jātu vidyante bhāvāḥ kvacana ke cana ||

Nowhere and at no time is any existent found to have arisen
from itself, from another, from both, or without a cause.
-/
@[simp] def denials : Theory Atom := fun _ => [
  ⋀ x, ∼(arises x ⋏ fromSelf x),
  ⋀ x, ∼(arises x ⋏ fromOther x),
  ⋀ x, ∼(arises x ⋏ fromSelf x ⋏ fromOther x),
  ⋀ x, ∼(arises x ⋏ causeless x)]

/-- Verse 1.1. Supplied: whatever arises does so in one of the four ways. -/
@[simp] def v1_1 (c : Conditional) : Argument Atom where
  text := denials
  supplied _ := [
    ⋀ x, c.of (arises x) (fromSelf x ⋎ fromOther x ⋎ fromSelf x ⋏ fromOther x ⋎ causeless x)]
  conclusion := nothingArises

namespace v1_1

/-! ### Does it prove that nothing arises? -/

theorem material_K3 : (v1_1 material).Valid K3 := by sem; grind

theorem material_CL : (v1_1 material).Valid CL := material_K3.mono

/-- Countermodel: arising is true only, and everything else is both true and false. -/
theorem material_LP : ¬ (v1_1 material).Valid LP := by
  sem; exact ⟨Unit, fun b a => b = true ∨ a ≠ arises (), by grind, by grind⟩

theorem material_FDE : ¬ (v1_1 material).Valid FDE := fun h => material_LP h.mono

theorem nonContraposing_CL : (v1_1 nonContraposing).Valid CL := by sem; grind

/-- Countermodel: arising is neither true nor false, and the four alternatives are false. -/
theorem nonContraposing_K3 : ¬ (v1_1 nonContraposing).Valid K3 := by
  sem; exact ⟨Unit, fun b a => b = false ∧ a ≠ arises (), by grind, by grind⟩

/-- Countermodel: as for `material_LP`. -/
theorem nonContraposing_LP : ¬ (v1_1 nonContraposing).Valid LP := by
  sem; exact ⟨Unit, fun b a => b = true ∨ a ≠ arises (), by grind, by grind⟩

theorem nonContraposing_FDE : ¬ (v1_1 nonContraposing).Valid FDE :=
  fun h => nonContraposing_LP h.mono

theorem contraposing_FDE : (v1_1 contraposing).Valid FDE := by sem; grind

theorem contraposing_LP : (v1_1 contraposing).Valid LP := contraposing_FDE.mono

theorem contraposing_K3 : (v1_1 contraposing).Valid K3 := contraposing_FDE.mono

theorem contraposing_CL : (v1_1 contraposing).Valid CL := contraposing_FDE.mono

/-! ### Does it refute the thesis that something arises?

Without gluts, yes. With gluts nothing is ever refuted (`Argument.not_refutes`), so we ask
which atoms must be both true and false for the premises and the thesis to hold together. -/

theorem refutes_K3 (c : Conditional) : (v1_1 c).Refutes K3 somethingArises := by
  cases c <;> sem <;> grind

theorem refutes_CL (c : Conditional) : (v1_1 c).Refutes CL somethingArises :=
  (refutes_K3 c).mono

variable {L : Logic} {D : Type} {G : Atom D → Prop}

/-- A glut in the arising of one thing is enough, whichever conditional is used. -/
theorem arises_suffices (h : L.gluts) (c : Conditional) (d : D) :
    GlutSet L ((v1_1 c).against somethingArises) D (· = arises d) := by
  refine ⟨fun b a => if b then a = arises d ∨ a = fromSelf d else a ≠ fromSelf d, ?_⟩
  cases c <;> sem <;> grind

/-- With the contraposing conditional, the arising of something must itself be a glut. -/
theorem gluts_contraposing (h : L.gluts) :
    MinimalGluts L ((v1_1 contraposing).against somethingArises) D G ↔
      ∃ d, G = (· = arises d) := by
  rw [minimalGluts_iff (K := fun a => ∃ d, a = arises d)]
  · exact ⟨fun ⟨_, ⟨d, e⟩, hG⟩ => ⟨d, e ▸ hG⟩, fun ⟨d, hG⟩ => ⟨_, ⟨d, rfl⟩, hG⟩⟩
  · rintro _ ⟨d, rfl⟩; exact arises_suffices h _ d
  · rintro H ⟨v, hv⟩; revert hv; sem; grind

/-- With the other two, a glut in any one of the four atoms about that thing will do. -/
theorem gluts_others (h : L.gluts) (c : Conditional) (hc : c ≠ contraposing) :
    MinimalGluts L ((v1_1 c).against somethingArises) D G ↔
      ∃ d, ∃ a ∈ [arises d, fromSelf d, fromOther d, causeless d], G = (· = a) := by
  rw [minimalGluts_iff (K := fun a => ∃ d, a ∈ [arises d, fromSelf d, fromOther d, causeless d])]
  · exact ⟨fun ⟨a, ⟨d, ha⟩, hG⟩ => ⟨d, a, ha, hG⟩, fun ⟨d, a, ha, hG⟩ => ⟨a, ⟨d, ha⟩, hG⟩⟩
  · rintro a ⟨d, ha⟩
    by_cases e : a = arises d
    · exact e ▸ arises_suffices h c d
    · refine ⟨fun b x => if b then x = arises d ∨ x = a else x ≠ arises d, ?_⟩
      cases c <;> sem <;> grind
  · rintro H ⟨v, hv⟩; revert hv; cases c <;> sem <;> grind

/-! ### Are the premises consistent, and is the supplied one needed? -/

/-- The premises are classically consistent over a non-empty domain, so the results above are
not empty. Model: something exists, and nothing is true of it. -/
theorem premises_consistent (c : Conditional) :
    ∃ (D : Type) (v : Bool → Atom D → Prop),
      Nonempty D ∧ CL.Admits v ∧ ∀ p ∈ (v1_1 c).premises D, p.eval v true :=
  ⟨Unit, fun b _ => b = false, ⟨()⟩, by cases c <;> sem⟩

/-- It is needed, even classically. Countermodel: something arises, in none of the four ways. -/
theorem text_alone : ¬ Entails CL denials nothingArises := by
  sem; exact ⟨Unit, fun b a => b = true ↔ a = arises (), by grind, by grind⟩

end v1_1

/-! ## A rival encoding of 1.1

Here "without a cause" is not an atom. It means neither from itself nor from another. -/

/-- The denials of 1.1, with "without a cause" defined. -/
@[simp] def rivalDenials : Theory Atom := fun _ => [
  ⋀ x, ∼(arises x ⋏ fromSelf x),
  ⋀ x, ∼(arises x ⋏ fromOther x),
  ⋀ x, ∼(arises x ⋏ fromSelf x ⋏ fromOther x),
  ⋀ x, ∼(arises x ⋏ ∼(fromSelf x) ⋏ ∼(fromOther x))]

/-- The rival with the exhaustiveness premise supplied after all. -/
@[simp] def rival (c : Conditional) : Argument Atom where
  text := rivalDenials
  supplied _ := [⋀ x, c.of (arises x)
    (fromSelf x ⋎ fromOther x ⋎ fromSelf x ⋏ fromOther x ⋎ ∼(fromSelf x) ⋏ ∼(fromOther x))]
  conclusion := nothingArises

namespace rival

/-- Without gluts, the denials are enough by themselves. -/
theorem text_alone_K3 : Entails K3 rivalDenials nothingArises := by sem; grind

theorem text_alone_CL : Entails CL rivalDenials nothingArises := by sem; grind

/-- Countermodel: arising is true only, and everything else is both true and false. -/
theorem text_alone_LP : ¬ Entails LP rivalDenials nothingArises := by
  sem; exact ⟨Unit, fun b a => b = true ∨ a ≠ arises (), by grind, by grind⟩

theorem text_alone_FDE : ¬ Entails FDE rivalDenials nothingArises := by
  sem; exact ⟨Unit, fun b a => b = true ∨ a ≠ arises (), by grind, by grind⟩

theorem valid_K3 (c : Conditional) : (rival c).Valid K3 := by cases c <;> sem <;> grind

theorem valid_CL (c : Conditional) : (rival c).Valid CL := (valid_K3 c).mono

theorem contraposing_FDE : (rival contraposing).Valid FDE := by sem; grind

theorem contraposing_LP : (rival contraposing).Valid LP := contraposing_FDE.mono

/-- Countermodel: as for `text_alone_LP`. -/
theorem others_LP (c : Conditional) (hc : c ≠ contraposing) : ¬ (rival c).Valid LP := by
  cases c <;> sem
  · exact ⟨Unit, fun b a => b = true ∨ a ≠ arises (), by grind, by grind⟩
  · exact ⟨Unit, fun b a => b = true ∨ a ≠ arises (), by grind, by grind⟩
  · exact absurd rfl hc

theorem others_FDE (c : Conditional) (hc : c ≠ contraposing) : ¬ (rival c).Valid FDE :=
  fun h => others_LP c hc h.mono

end rival

end Mmk.Ch01

namespace Mmk

variable {D : Type}

/-! ## In 1.1, "from both" is redundant

These hold of every valuation, and so in all four logics. -/

open Atom

/-- As a denial, it follows from the denial of either one. -/
theorem both_redundant_denial (v : Bool → Atom D → Prop) (x : D)
    (h : (∼(arises x ⋏ fromSelf x) : Formula D Atom).eval v true ∨
      (∼(arises x ⋏ fromOther x) : Formula D Atom).eval v true) :
    (∼(arises x ⋏ fromSelf x ⋏ fromOther x) : Formula D Atom).eval v true := by
  revert h; sem; grind

/-- As a disjunct, it changes neither when the disjunction is told true nor when it is told
false. -/
theorem both_redundant_disjunct (v : Bool → Atom D → Prop) (x : D) (b : Bool) :
    (fromSelf x ⋎ fromOther x ⋎ fromSelf x ⋏ fromOther x ⋎ causeless x : Formula D Atom).eval v b ↔
      (fromSelf x ⋎ fromOther x ⋎ causeless x : Formula D Atom).eval v b := by
  cases b <;> sem <;> grind

end Mmk
