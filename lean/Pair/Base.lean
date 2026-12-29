module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace PairExtension

/-- Real masses on a finite type. Allowing zero atoms makes conditioning closed. -/
structure Law (X : Type) [Fintype X] where
  mass : X → ℝ
  pos : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {μ : Law X} {ν : Law Y} {ρ : Law Z} {a : ℝ}

namespace Law
variable (μ ν)
def E (f : X → ℝ) : ℝ := ∑ x, μ.mass x * f x

theorem mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : μ.E f ≤ μ.E g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.pos x)

@[simp] theorem const (c : ℝ) : μ.E (fun _ => c) = c := by
  rw [E, ← Finset.sum_mul, μ.total, one_mul]

theorem add (f g : X → ℝ) : μ.E (fun x => f x + g x) = μ.E f + μ.E g := by
  simp [E, mul_add, Finset.sum_add_distrib]

theorem sub (f g : X → ℝ) : μ.E (fun x => f x - g x) = μ.E f - μ.E g := by
  simp [E, mul_sub, Finset.sum_sub_distrib]

theorem neg (f : X → ℝ) : μ.E (fun x => -f x) = -μ.E f := by simp [E]

theorem mul (c : ℝ) (f : X → ℝ) : μ.E (fun x => c * f x) = c * μ.E f := by
  simp [E, Finset.mul_sum, mul_left_comm c]

theorem right (f : X → ℝ) (c : ℝ) : μ.E (fun x => f x * c) = μ.E f * c := by
  simp [E, Finset.sum_mul, mul_assoc]

theorem swap (f : X → Y → ℝ) :
    μ.E (fun x => ν.E (f x)) = ν.E (fun y => μ.E fun x => f x y) := by
  simp only [E, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem cong {f g : X → ℝ} (h : ∀ x, f x = g x) : μ.E f = μ.E g :=
  congrArg μ.E (funext h)

theorem upper {f : X → ℝ} {b : ℝ} (h : ∀ x, f x ≤ b) : μ.E f ≤ b :=
  (μ.mono (g := fun _ => b) h).trans_eq (μ.const b)

theorem lower {f : X → ℝ} {b : ℝ} (h : ∀ x, b ≤ f x) : b ≤ μ.E f :=
  (μ.const b).symm.trans_le (μ.mono h)

include μ in
theorem inhabited : Nonempty X := by
  by_contra! h
  simpa using μ.total
end Law

/-- A pair density with both marginal identities and excess at most a. -/
structure Link (μ : Law X) (ν : Law Y) (a : ℝ) where
  w : X → Y → ℝ
  pos : ∀ x y, 0 ≤ w x y
  cap : ∀ x y, w x y ≤ 1 + a
  row : ∀ x, ν.E (w x) = 1
  col : ∀ y, μ.E (fun x => w x y) = 1

namespace Link
variable (A : Link μ ν a) (B : Link ν ρ a) (C : Link ρ μ a)

def gap (x : X) (y : Y) := 1 + a - A.w x y
theorem gp (x : X) (y : Y) : 0 ≤ A.gap x y := sub_nonneg.mpr (A.cap x y)
theorem gr (x : X) : ν.E (A.gap x) = a := by
  unfold gap
  rw [Law.sub, Law.const, A.row]; ring
theorem gc (y : Y) : μ.E (fun x => A.gap x y) = a := by
  unfold gap
  rw [Law.sub, Law.const, A.col]; ring

def overlap (y : Y) (x : X) := ρ.E fun z => B.gap y z * C.gap z x

theorem op (y : Y) (x : X) : 0 ≤ overlap B C y x :=
  ρ.lower fun z => mul_nonneg (B.gp y z) (C.gp z x)

theorem orow (x : X) : ν.E (fun y => overlap B C y x) = a^2 := by
  unfold overlap
  rw [Law.swap]
  simp only [Law.right, B.gc, Law.mul, C.gc, sq]

theorem ocol (y : Y) : μ.E (overlap B C y) = a^2 := by
  unfold overlap
  rw [Law.swap]
  simp only [Law.mul, C.gr, Law.right, B.gr, sq]

theorem common (y : Y) (x : X) :
    ρ.E (fun z => B.w y z * C.w z x) = (1-a^2) + overlap B C y x := by
  unfold overlap gap
  simp only [sub_mul, mul_sub, Law.sub, Law.const, Law.mul, Law.right, B.row, C.col]
  ring

def s (f : X → Y → ℝ) (x : X) := ν.E fun y => A.w x y * f x y
def t (f : X → Y → ℝ) (y : Y) := μ.E fun x => A.w x y * f x y

theorem mean (f : X → Y → ℝ) : μ.E (A.s f) = ν.E (A.t f) := Law.swap _ _ _
end Link
end PairExtension
