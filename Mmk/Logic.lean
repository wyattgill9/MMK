/-!
# One semantics, four logics

A valuation says separately whether an atom is *told true* and whether it is *told false*.
A logic is nothing more than the valuations it admits:

|               | no gaps | gaps |
|---------------|---------|------|
| **no gluts**  | CL      | K3   |
| **gluts**     | LP      | FDE  |
-/

namespace Mmk

/-- First-order formulas over a domain `D`, with atoms drawn from a vocabulary `A`. -/
inductive Formula (D : Type) (A : Type → Type) where
  | atom (a : A D)
  | neg  (p : Formula D A)
  | and  (p q : Formula D A)
  | cond (p q : Formula D A)
  | all  (p : D → Formula D A)

namespace Formula

variable {D : Type} {A : Type → Type}

instance : Coe (A D) (Formula D A) := ⟨atom⟩

def or  (p q : Formula D A) : Formula D A := neg (and (neg p) (neg q))
def mat (p q : Formula D A) : Formula D A := neg (and p (neg q))
def ex  (p : D → Formula D A) : Formula D A := neg (all fun x => neg (p x))

/-- `cond` in both directions. This is RM3's conditional in LP and Łukasiewicz's in K3. -/
def contra (p q : Formula D A) : Formula D A := and (cond p q) (cond (neg q) (neg p))

/-- `p.eval v true`: `p` is told true. `p.eval v false`: `p` is told false. -/
def eval (v : Bool → A D → Prop) : Bool → Formula D A → Prop
  | b,     atom a   => v b a
  | b,     neg p    => p.eval v !b
  | true,  and p q  => p.eval v true ∧ q.eval v true
  | false, and p q  => p.eval v false ∨ q.eval v false
  | true,  cond p q => p.eval v true → q.eval v true
  | false, cond p q => p.eval v true ∧ q.eval v false
  | true,  all p    => ∀ x, (p x).eval v true
  | false, all p    => ∃ x, (p x).eval v false

end Formula

prefix:max "∼" => Formula.neg
infixr:35 " ⋏ " => Formula.and
infixr:30 " ⋎ " => Formula.or
infixr:25 " ⊃ " => Formula.mat
infixr:25 " ⇒ " => Formula.cond
infixr:25 " ⟶ " => Formula.contra
macro:25 "⋀ " x:ident ", " p:term:25 : term => `(Formula.all fun $x => $p)
macro:25 "⋁ " x:ident ", " p:term:25 : term => `(Formula.ex fun $x => $p)

/-- Three readings of "if … then". They agree in CL and come apart elsewhere. -/
inductive Conditional where
  /-- `p ⊃ q`: not both `p` and not-`q`. -/
  | material
  /-- `p ⇒ q`: supports modus ponens in all four logics, but modus tollens only in CL. -/
  | nonContraposing
  /-- `p ⟶ q`: supports modus ponens and modus tollens in all four logics. -/
  | contraposing

def Conditional.of {D A} : Conditional → Formula D A → Formula D A → Formula D A
  | material,        p, q => p ⊃ q
  | nonContraposing, p, q => p ⇒ q
  | contraposing,    p, q => p ⟶ q

structure Logic where
  gluts : Bool
  gaps  : Bool

namespace Logic

def CL  : Logic := ⟨false, false⟩
def K3  : Logic := ⟨false, true⟩
def LP  : Logic := ⟨true,  false⟩
def FDE : Logic := ⟨true,  true⟩

def Admits (L : Logic) {α : Type} (v : Bool → α → Prop) : Prop :=
  (L.gluts ∨ ∀ a, ¬(v true a ∧ v false a)) ∧ (L.gaps ∨ ∀ a, v true a ∨ v false a)

/-- `M ≤ L`: every valuation `M` admits, `L` admits too. -/
instance : LE Logic := ⟨fun M L => (M.gluts → L.gluts) ∧ (M.gaps → L.gaps)⟩

instance (M L : Logic) : Decidable (M ≤ L) :=
  inferInstanceAs (Decidable ((M.gluts → L.gluts) ∧ (M.gaps → L.gaps)))

theorem Admits.mono {M L : Logic} (h : M ≤ L) {α : Type} {v : Bool → α → Prop}
    (hv : M.Admits v) : L.Admits v :=
  ⟨hv.1.imp_left h.1, hv.2.imp_left h.2⟩

end Logic

/-- A sentence makes sense over any domain. -/
abbrev Sentence (A : Type → Type) := ∀ D, Formula D A
abbrev Theory (A : Type → Type) := ∀ D, List (Formula D A)

variable {A : Type → Type}

def Entails (L : Logic) (Γ : Theory A) (c : Sentence A) : Prop :=
  ∀ D v, L.Admits v → (∀ p ∈ Γ D, p.eval v true) → (c D).eval v true

def Consistent (L : Logic) (Γ : Theory A) : Prop :=
  ∃ D v, L.Admits v ∧ ∀ p ∈ Γ D, p.eval v true

/-- Some model of `Γ` over `D` makes exactly the atoms in `G` both true and false. -/
def GlutSet (L : Logic) (Γ : Theory A) (D : Type) (G : A D → Prop) : Prop :=
  ∃ v, L.Admits v ∧ (∀ p ∈ Γ D, p.eval v true) ∧ ∀ a, G a ↔ v true a ∧ v false a

/-- `G` is a glut set of `Γ`, and no glut set is strictly smaller. -/
def MinimalGluts (L : Logic) (Γ : Theory A) (D : Type) (G : A D → Prop) : Prop :=
  GlutSet L Γ D G ∧ ∀ H, GlutSet L Γ D H → (∀ a, H a → G a) → ∀ a, G a → H a

/-- If each atom in `K` suffices alone, and every model needs one of them,
then the minimal glut sets are exactly the singletons from `K`. -/
theorem minimalGluts_iff {L : Logic} {Γ : Theory A} {D : Type} {K G : A D → Prop}
    (single : ∀ a, K a → GlutSet L Γ D (· = a))
    (needed : ∀ H, GlutSet L Γ D H → ∃ a, K a ∧ H a) :
    MinimalGluts L Γ D G ↔ ∃ a, K a ∧ G = (· = a) := by
  constructor
  · intro ⟨hG, least⟩
    obtain ⟨a, ha, hGa⟩ := needed G hG
    exact ⟨a, ha, funext fun b => propext
      ⟨least _ (single a ha) (fun _ e => e ▸ hGa) b, fun e => e ▸ hGa⟩⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨single a ha, fun H hH sub b hb => ?_⟩
    obtain ⟨c, _, hc⟩ := needed H hH
    exact hb ▸ sub c hc ▸ hc

/-- A verse read as an argument. What we add to the text is kept apart from the text. -/
structure Argument (A : Type → Type) where
  text       : Theory A
  supplied   : Theory A
  conclusion : Sentence A

namespace Argument

def premises (a : Argument A) : Theory A := fun D => a.text D ++ a.supplied D

/-- The argument establishes its conclusion. -/
def Valid (a : Argument A) (L : Logic) : Prop := Entails L a.premises a.conclusion

/-- The premises together with an opponent's thesis. -/
def against (a : Argument A) (t : Sentence A) : Theory A := fun D => t D :: a.premises D

/-- The argument leaves no room for the thesis `t`, whether or not it establishes `∼t`. -/
def Refutes (a : Argument A) (L : Logic) (t : Sentence A) : Prop := ¬ Consistent L (a.against t)

variable {a : Argument A} {t : Sentence A} {L M : Logic}

theorem Valid.mono (ha : a.Valid L) (h : M ≤ L := by decide) : a.Valid M :=
  fun D v hv => ha D v (hv.mono h)

theorem Refutes.mono (ha : a.Refutes L t) (h : M ≤ L := by decide) : a.Refutes M t :=
  fun ⟨D, v, hv, hp⟩ => ha ⟨D, v, hv.mono h, hp⟩

/-- Where gluts are allowed, no argument refutes any thesis: make every atom both true and
false, and every formula is true. `MinimalGluts` asks the informative question instead. -/
theorem not_refutes (h : L.gluts) (a : Argument A) (t : Sentence A) : ¬ a.Refutes L t := by
  have all_true (p : Formula Unit A) : ∀ b, p.eval (fun _ _ => True) b := by
    induction p <;> intro b <;> cases b <;> simp_all [Formula.eval]
  exact fun hr => hr ⟨Unit, fun _ _ => True, ⟨.inl h, .inr fun _ => .inl trivial⟩,
    fun p _ => all_true p true⟩

end Argument

/-- Unfold a claim about an argument into plain logic. -/
macro "sem" : tactic => `(tactic|
  simp [Argument.Valid, Argument.Refutes, Argument.against, Argument.premises, Entails, Consistent,
    Logic.Admits, Logic.CL, Logic.K3, Logic.LP, Logic.FDE, Conditional.of,
    Formula.eval, Formula.or, Formula.mat, Formula.ex, Formula.contra])

end Mmk
