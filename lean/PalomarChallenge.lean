module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section
noncomputable section
/-! Statement file only. All definitions used in the claims are given below.
The six proof holes belong solely to Comparator's specification. -/
namespace PairExtension
open scoped Classical
/-- Real masses on a finite type. Allowing zero atoms makes conditioning closed. -/
structure Law (X : Type) [Fintype X] where
  mass : X → ℝ
  pos : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

def Law.E {X : Type} [Fintype X] (μ : Law X) (f : X → ℝ) : ℝ := ∑ x, μ.mass x * f x

def hit {T : Type} (x y : T) : ℝ := if x = y then 1 else 0

variable {r : ℕ} (X : Fin r → Type) [∀ j, Fintype (X j)]
abbrev Tuple := ∀ j, X j
abbrev Density := ∀ i j, X i → X j → ℝ

variable {X}
/-- Only distinct indices carry constraints. The diagonal entries may be arbitrary. -/
structure Compatible (μ : ∀ j, Law (X j)) (W : Density X) (a : ℝ) : Prop where
  symm : ∀ i j, i ≠ j → ∀ x y, W i j x y = W j i y x
  pos : ∀ i j, i ≠ j → ∀ x y, 0 ≤ W i j x y
  cap : ∀ i j, i ≠ j → ∀ x y, W i j x y ≤ 1+a
  row : ∀ i j, i ≠ j → ∀ x, (μ j).E (W i j x) = 1

/-- A joint law with prescribed singleton and pair masses on the dependent product. -/
structure Realizes (μ : ∀ j, Law (X j)) (W : Density X) (P : Law (Tuple X)) : Prop where
  single : ∀ i x, P.E (fun t => hit (t i) x) = (μ i).mass x
  pair : ∀ i j, i ≠ j → ∀ x y, P.E (fun t => hit (t i) x * hit (t j) y) =
    (μ i).mass x * (μ j).mass y * W i j x y

def linearB (r : ℕ) : ℝ := 9*r/2-5

def correction (r : ℕ) : ℝ := ∑ j ∈ Finset.Ico 3 r, 1/(j : ℝ)

def harmonicB (r : ℕ) : ℝ := 4*r-5+2*correction r

namespace Partite
variable {r : ℕ} {α : Type} [Fintype α] (G : SimpleGraph (Fin r × α))

def degree (i : Fin r) (x : α) (j : Fin r) : ℕ :=
  (Finset.univ.filter fun y => G.Adj (i,x) (j,y)).card

def IsTransversal (t : Fin r → α) : Prop :=
  ∀ i j, i ≠ j → G.Adj (i,t i) (j,t j)

/-- Tuple indices choose one vertex from every part. -/
def HasDecomposition : Prop :=
  ∃ w : (Fin r → α) → ℝ, (∀ t, 0 ≤ w t) ∧
    (∀ t, ¬ IsTransversal G t → w t = 0) ∧
    ∀ i j x y, G.Adj (i,x) (j,y) →
      (∑ t : Fin r → α, if t i = x ∧ t j = y then w t else 0) = 1

def PartiteGraph : Prop := ∀ i x y, ¬ G.Adj (i,x) (i,y)

variable (d : Fin r → α → ℕ)

def Balanced : Prop := ∀ i x j, i ≠ j → degree G i x j = d i x

def Dense (D : ℝ) : Prop :=
  ∀ i x, (1-1/D)*(Fintype.card α : ℝ) ≤ (d i x : ℝ)

abbrev Colored (r k : ℕ) := Fin (r-1) × Fin k

def obstruction (r k : ℕ) : SimpleGraph (Fin r × Colored r k) where
  Adj u v := u.1 ≠ v.1 ∧ u.2.1 ≠ v.2.1
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Uniform guarantee over every finite part size. -/
def Guarantees (r : ℕ) (δ : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] (G : SimpleGraph (Fin r × α)) (d : Fin r → α → ℕ),
    PartiteGraph G → Balanced G d →
    (∀ i x, (1-δ)*(Fintype.card α : ℝ) ≤ (d i x : ℝ)) → HasDecomposition G

/-- Supremum of missing-degree fractions for which every locally balanced graph works. -/
def deficit (r : ℕ) := sSup {δ : ℝ | Guarantees r δ}

end Partite
end PairExtension

open PairExtension PairExtension.Partite

namespace PalomarPair
variable {r : ℕ} {X : Fin r → Type} [∀ i, Fintype (X i)]
    {μ : ∀ j, Law (X j)} {W : Density X}

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem pairExtensionLinear (hr : 3 ≤ r) (h : Compatible μ W (1/linearB r)) :
    ∃ P, Realizes μ W P :=
  by sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem pairExtensionHarmonic (hr : 3 ≤ r) (h : Compatible μ W (1/harmonicB r)) :
    ∃ P, Realizes μ W P :=
  by sorry

variable {α : Type} [Fintype α] {G : SimpleGraph (Fin r × α)} {d : Fin r → α → ℕ}

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem decompositionLinear (hr : 3 ≤ r) (hg : PartiteGraph G) (h : Balanced G d)
    (u : Dense d (9*r-8)) : HasDecomposition G :=
  by sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem decompositionHarmonic (hr : 3 ≤ r) (hg : PartiteGraph G) (h : Balanced G d)
    (u : Dense d (8*r-8+4*correction r)) : HasDecomposition G :=
  by sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem noDecomposition {k : ℕ} (hr : 3 ≤ r) (hk : 1 ≤ k) :
    ¬ HasDecomposition (obstruction r k) :=
  by sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem optimalOrder : Asymptotics.IsTheta Filter.atTop deficit (fun r => 1/(r:ℝ)) :=
  by sorry

end PalomarPair
