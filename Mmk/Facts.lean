import Mmk.Logic

/-! # Facts cited in `docs/decisions.md` -/

namespace Mmk

open Logic Conditional

variable {D : Type} {A : Type → Type} {v : Bool → A D → Prop} {p q : Formula D A}

/-! ## When a conditional is told true, and told false -/

theorem truth_material : (p ⊃ q).eval v true ↔ p.eval v false ∨ q.eval v true := by
  simp [Formula.mat, Formula.eval]

theorem truth_nonContraposing : (p ⇒ q).eval v true ↔ (p.eval v true → q.eval v true) := by
  simp [Formula.eval]

theorem truth_contraposing : (p ⟶ q).eval v true ↔
    (p.eval v true → q.eval v true) ∧ (q.eval v false → p.eval v false) := by
  simp [Formula.contra, Formula.eval]

/-- All three are told false by a counterexample, and by nothing else. -/
theorem falsity (c : Conditional) :
    (c.of p q).eval v false ↔ p.eval v true ∧ q.eval v false := by
  cases c <;> simp [Conditional.of, Formula.contra, Formula.mat, Formula.eval, and_comm]

/-! ## Gluts and gaps come only from atoms -/

theorem no_glut (h : ∀ a, ¬(v true a ∧ v false a)) (p : Formula D A) :
    ¬(p.eval v true ∧ p.eval v false) := by
  induction p <;> simp_all [Formula.eval] <;> grind

theorem no_gap (h : ∀ a, v true a ∨ v false a) (p : Formula D A) :
    p.eval v true ∨ p.eval v false := by
  induction p with
  | all p ih =>
    by_cases k : ∀ x, (p x).eval v true
    · exact .inl k
    · obtain ⟨x, hx⟩ := Classical.not_forall.mp k
      exact .inr ⟨x, (ih x).resolve_left hx⟩
  | _ => simp_all [Formula.eval] <;> grind

/-! ## Modus ponens and modus tollens

Failures are shown with two atoms, `true` for `p` and `false` for `q`. -/

def ModusPonens (c : Conditional) (L : Logic) : Prop :=
  ∀ {D A} (v : Bool → A D → Prop) (p q : Formula D A), L.Admits v →
    (c.of p q).eval v true → p.eval v true → q.eval v true

def ModusTollens (c : Conditional) (L : Logic) : Prop :=
  ∀ {D A} (v : Bool → A D → Prop) (p q : Formula D A), L.Admits v →
    (c.of p q).eval v true → q.eval v false → p.eval v false

theorem ModusPonens.mono {c : Conditional} {L M : Logic} (hc : ModusPonens c L)
    (h : M ≤ L := by decide) : ModusPonens c M := fun v p q hv => hc v p q (hv.mono h)

theorem ModusTollens.mono {c : Conditional} {L M : Logic} (hc : ModusTollens c L)
    (h : M ≤ L := by decide) : ModusTollens c M := fun v p q hv => hc v p q (hv.mono h)

/-- A valuation of two atoms that breaks a rule. -/
local macro "countermodel " v:term : tactic => `(tactic| (
  intro h
  have := @h Unit (fun _ => Bool) $v (.atom true) (.atom false)
  revert this; sem))

theorem mp_material_K3 : ModusPonens material K3 := by
  intro D A v p q hv h hp
  have := no_glut (v := v) (by simpa [Admits, K3] using hv) p
  simp only [Conditional.of, truth_material] at h; grind

theorem mp_material_CL : ModusPonens material CL := mp_material_K3.mono

/-- Countermodel: `p` is both true and false, and `q` is false only. -/
theorem mp_material_LP : ¬ ModusPonens material LP := by
  countermodel fun b a => b = false ∨ a = true

theorem mp_material_FDE : ¬ ModusPonens material FDE := fun h => mp_material_LP h.mono

theorem mp_nonContraposing (L : Logic) : ModusPonens nonContraposing L :=
  fun _ _ _ _ h => h

theorem mp_contraposing (L : Logic) : ModusPonens contraposing L :=
  fun _ _ _ _ h => h.1

theorem mt_material_K3 : ModusTollens material K3 := by
  intro D A v p q hv h hq
  have := no_glut (v := v) (by simpa [Admits, K3] using hv) q
  simp only [Conditional.of, truth_material] at h; grind

theorem mt_material_CL : ModusTollens material CL := mt_material_K3.mono

/-- Countermodel: `p` is true only, and `q` is both true and false. -/
theorem mt_material_LP : ¬ ModusTollens material LP := by
  countermodel fun b a => b = true ∨ a = false

theorem mt_material_FDE : ¬ ModusTollens material FDE := fun h => mt_material_LP h.mono

theorem mt_nonContraposing_CL : ModusTollens nonContraposing CL := by
  intro D A v p q hv h hq
  have hv : (∀ a, ¬(v true a ∧ v false a)) ∧ ∀ a, v true a ∨ v false a := by
    simpa [Admits, CL] using hv
  exact (no_gap hv.2 p).resolve_left fun hp => no_glut hv.1 q ⟨h hp, hq⟩

/-- Countermodel: `p` is neither true nor false, and `q` is false only. -/
theorem mt_nonContraposing_K3 : ¬ ModusTollens nonContraposing K3 := by
  countermodel fun b a => b = false ∧ a = false

/-- Countermodel: as for `mt_material_LP`. -/
theorem mt_nonContraposing_LP : ¬ ModusTollens nonContraposing LP := by
  countermodel fun b a => b = true ∨ a = false

theorem mt_nonContraposing_FDE : ¬ ModusTollens nonContraposing FDE :=
  fun h => mt_nonContraposing_LP h.mono

theorem mt_contraposing (L : Logic) : ModusTollens contraposing L :=
  fun _ _ _ _ h => h.2

/-! ## The contraposing conditional is RM3's in LP and Łukasiewicz's in K3 -/

/-- False, intermediate, true. -/
inductive Three where
  | f | i | t

namespace Three

/-- The conditional of RM3. -/
def rm3 : Three → Three → Three
  | f, _ => t
  | _, t => t
  | i, i => i
  | _, _ => f

/-- Łukasiewicz's three-valued conditional. -/
def luk : Three → Three → Three
  | f, _ => t
  | _, t => t
  | i, i => t
  | t, f => f
  | _, _ => i

/-- What a value is told. The intermediate value is both in LP and neither in K3. -/
def told (both : Prop) : Three → Bool → Prop
  | t, b => b = true
  | f, b => b = false
  | i, _ => both

end Three

/-- `p` has the three-valued truth value `x`. -/
def HasValue (both : Prop) (v : Bool → A D → Prop) (p : Formula D A) (x : Three) : Prop :=
  ∀ b, p.eval v b ↔ x.told both b

/-- In LP every formula has one of the three values, with the intermediate one as both. -/
theorem hasValue_LP (hv : LP.Admits v) (p : Formula D A) : ∃ x, HasValue True v p x := by
  have := no_gap (v := v) (by simpa [Admits, LP] using hv) p
  by_cases ht : p.eval v true <;> by_cases hf : p.eval v false
  · exact ⟨.i, by simp [HasValue, Three.told, *]⟩
  · exact ⟨.t, by simp [HasValue, Three.told, *]⟩
  · exact ⟨.f, by simp [HasValue, Three.told, *]⟩
  · simp_all

/-- In K3 every formula has one of the three values, with the intermediate one as neither. -/
theorem hasValue_K3 (hv : K3.Admits v) (p : Formula D A) : ∃ x, HasValue False v p x := by
  have := no_glut (v := v) (by simpa [Admits, K3] using hv) p
  by_cases ht : p.eval v true <;> by_cases hf : p.eval v false
  · simp_all
  · exact ⟨.t, by simp [HasValue, Three.told, *]⟩
  · exact ⟨.f, by simp [HasValue, Three.told, *]⟩
  · exact ⟨.i, by simp [HasValue, Three.told, *]⟩

theorem contra_rm3 {x y : Three} (hp : HasValue True v p x) (hq : HasValue True v q y) :
    HasValue True v (p ⟶ q) (x.rm3 y) := by
  intro b
  cases b <;> cases x <;> cases y <;>
    simp [Formula.contra, Formula.eval, hp _, hq _, Three.told, Three.rm3]

theorem contra_luk {x y : Three} (hp : HasValue False v p x) (hq : HasValue False v q y) :
    HasValue False v (p ⟶ q) (x.luk y) := by
  intro b
  cases b <;> cases x <;> cases y <;>
    simp [Formula.contra, Formula.eval, hp _, hq _, Three.told, Three.luk]

end Mmk
