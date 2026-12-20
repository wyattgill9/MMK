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

def or (p q : Formula D A) : Formula D A := neg (and (neg p) (neg q))
def ex (p : D → Formula D A) : Formula D A := neg (all fun x => neg (p x))

/-- `p.eval v true`: `p` is told true. `p.eval v false`: `p` is told false.

A conditional is told true when truth carries forwards and falsity carries backwards,
so modus ponens and modus tollens hold in all four logics. -/
def eval (v : Bool → A D → Prop) : Bool → Formula D A → Prop
  | b,     atom a   => v b a
  | b,     neg p    => p.eval v !b
  | true,  and p q  => p.eval v true ∧ q.eval v true
  | false, and p q  => p.eval v false ∨ q.eval v false
  | true,  cond p q => (p.eval v true → q.eval v true) ∧ (q.eval v false → p.eval v false)
  | false, cond p q => p.eval v true ∧ q.eval v false
  | true,  all p    => ∀ x, (p x).eval v true
  | false, all p    => ∃ x, (p x).eval v false

end Formula

prefix:max "∼" => Formula.neg
infixr:35 " ⋏ " => Formula.and
infixr:30 " ⋎ " => Formula.or
infixr:25 " ⇒ " => Formula.cond
macro:25 "⋀ " x:ident ", " p:term:25 : term => `(Formula.all fun $x => $p)
macro:25 "⋁ " x:ident ", " p:term:25 : term => `(Formula.ex fun $x => $p)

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

end Logic

/-- A verse read as an argument, over any domain `D`.
The premises we add to the text are kept apart from the text. -/
structure Argument (A : Type → Type) where
  text       : ∀ D, List (Formula D A)
  supplied   : ∀ D, List (Formula D A)
  conclusion : ∀ D, Formula D A

namespace Argument

variable {A : Type → Type}

def premises (a : Argument A) (D : Type) : List (Formula D A) := a.text D ++ a.supplied D

def Valid (a : Argument A) (L : Logic) : Prop :=
  ∀ D v, L.Admits v → (∀ p ∈ a.premises D, p.eval v true) → (a.conclusion D).eval v true

/-- Validity carries over to any logic `M` that admits no more than `L` does. -/
theorem Valid.mono {a : Argument A} {L M : Logic} (ha : a.Valid L)
    (h : (M.gluts → L.gluts) ∧ (M.gaps → L.gaps) := by decide) : a.Valid M :=
  fun D v hv => ha D v ⟨hv.1.imp_left h.1, hv.2.imp_left h.2⟩

end Argument

/-- Unfold a claim about an argument into plain logic. -/
macro "sem" : tactic => `(tactic|
  simp [Argument.Valid, Argument.premises, Logic.Admits, Logic.CL, Logic.K3, Logic.LP,
    Logic.FDE, Formula.eval, Formula.or, Formula.ex])

end Mmk
