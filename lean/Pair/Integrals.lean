module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import Pair.Operator

@[expose] public section
noncomputable section
namespace PairExtension
namespace Link

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {μ : Law X} {ν : Law Y} {ρ : Law Z} {a : ℝ}
variable (A : Link μ ν a) (B : Link ν ρ a) (C : Link ρ μ a)
  (f : X → Y → ℝ) (g : Y → Z → ℝ) (i : Z → X → ℝ)

def cost (x : X) := ν.E fun y => A.w x y * overlap B C y x

theorem costBounds (x : X) : 0 ≤ cost A B C x ∧ cost A B C x ≤ (1+a)*a^2 := by
  constructor
  · exact ν.lower fun y => mul_nonneg (A.pos x y) (op B C y x)
  · refine (ν.mono (g := fun y => (1+a)*overlap B C y x)
      (fun y => mul_le_mul_of_nonneg_right (A.cap x y) (op B C y x))).trans_eq ?_
    rw [Law.mul, orow]

theorem rhsBounds (x : X) : -a^3 ≤ A.s (rhs B C) x ∧ A.s (rhs B C) x ≤ a^2 := by
  have e : A.s (rhs B C) x = a^2 - cost A B C x := by
    unfold s rhs cost
    simp only [common, ← sub_sub, mul_sub, Law.sub, Law.right, A.row]
    ring
  constructor <;> linarith [ (costBounds A B C x).1, (costBounds A B C x).2 ]

theorem pairBounds (x : X) (y : Y) : -a ≤ rhs B C x y ∧ rhs B C x y ≤ a^2 := by
  unfold rhs
  have e := ρ.mono (f := fun z => B.w y z * C.w z x) (g := fun z => B.w y z * (1+a))
    fun z => mul_le_mul_of_nonneg_left (C.cap z x) (B.pos y z)
  rw [Law.right, B.row] at e
  constructor
  · linarith
  · rw [common]; linarith [op B C y x]

def inc (x : X) := ν.E fun y => A.w x y * f x y * ((1-a^2) + overlap B C y x)
def rev (x : X) := ρ.E fun z => C.w z x * i z x * ((1-a^2) + overlap A B x z)
def opp (x : X) := ν.E fun y => ρ.E fun z => A.w x y * C.w z x * (B.w y z * g y z)

theorem revMean : μ.E (rev A B C i) = ρ.E (inc C A B i) := Law.swap _ _ _

theorem oppMean : μ.E (opp A B C g) = ν.E (inc B C A g) := by
  unfold opp inc
  rw [Law.swap]
  apply ν.cong; intro y
  rw [Law.swap]
  apply ρ.cong; intro z
  rw [← common, ← Law.mul]
  apply μ.cong; intro x
  ring

/-- Two incident terms and one opposite term in the one-coordinate equation. -/
theorem splitRow (x : X) : A.s (edge B C f g i) x =
    inc A B C f x + rev A B C i x + opp A B C g x := by
  unfold s edge inc rev opp
  simp only [← common, ← Law.mul]
  rw [Law.swap ρ ν]
  simp only [← Law.add]
  apply ν.cong; intro y
  apply ρ.cong; intro z
  ring

variable {A B C f g i} {l P m : ℝ}

theorem incBound (p : 0 ≤ P) (u : ∀ x y, f x y ≤ P) (x : X) :
    inc A B C f x ≤ (1-a^2)*A.s f x + (1+a)*a^2*P := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (costBounds A B C x).2 p))
  unfold inc s cost
  rw [← Law.mul, ← Law.right, ← Law.add]
  apply ν.mono; intro y
  linarith only [mul_le_mul_of_nonneg_left (u x y) (mul_nonneg (A.pos x y) (op B C y x))]

theorem revBound (p : 0 ≤ P) (u : ∀ z x, i z x ≤ P) (x : X) :
    rev A B C i x ≤ (1-a^2)*C.t i x + (1+a)*a^2*P := by
  have e : (1+a)*a^2*P = ρ.E (fun z => (1+a)*overlap A B x z*P) := by
    rw [Law.right, Law.mul, ocol]
  rw [e]
  unfold rev t
  rw [← Law.mul, ← Law.add]
  apply ρ.mono; intro z
  have r := mul_le_mul_of_nonneg_right (C.cap z x) (op A B x z)
  have h := mul_le_mul_of_nonneg_left (u z x) (mul_nonneg (C.pos z x) (op A B x z))
  linarith only [h, mul_le_mul_of_nonneg_right r p]

/-- The opposite term in (7). The two subtracted averages use the lower bounds
my and mz. Applying this result to the negated functions uses the upper bounds. -/
theorem oppBound (ha : 0 < a) (p : 0 ≤ P) (u : ∀ y z, g y z ≤ P)
    (my : ∀ y, m ≤ B.s g y) (mz : ∀ z, m ≤ B.t g z) (x : X) :
    opp A B C g x ≤ (1+a)^2 * ν.E (B.s g) - 2*(1+a)*a*m + (1+a)*a^2*P := by
  have h : 0 ≤ 1+a := by linarith
  have eq : opp A B C g x =
      (1+a)^2 * ν.E (B.s g) -
      (1+a) * ν.E (fun y => A.gap x y * B.s g y) -
      (1+a) * ρ.E (fun z => C.gap z x * B.t g z) +
      ν.E (fun y => ρ.E fun z => A.gap x y * C.gap z x * (B.w y z * g y z)) := by
    unfold opp s t
    simp only [← Law.mul]
    rw [Law.swap ρ ν]
    simp only [← Law.sub, ← Law.add]
    apply ν.cong; intro y
    apply ρ.cong; intro z
    unfold gap
    ring
  have e1 := ν.mono (f := fun y => A.gap x y * m) (g := fun y => A.gap x y * B.s g y)
    fun y => mul_le_mul_of_nonneg_left (my y) (A.gp x y)
  have e2 := ρ.mono (f := fun z => C.gap z x * m) (g := fun z => C.gap z x * B.t g z)
    fun z => mul_le_mul_of_nonneg_left (mz z) (C.gp z x)
  rw [Law.right, A.gr] at e1
  rw [Law.right, C.gc] at e2
  have e3 : ν.E (fun y => ρ.E fun z => A.gap x y * C.gap z x * (B.w y z * g y z)) ≤
      (1+a)*a^2*P := by
    refine le_trans (ν.mono (g := fun y => ρ.E fun z =>
      A.gap x y * C.gap z x * ((1+a)*P)) ?_) ?_
    · intro y
      apply ρ.mono; intro z
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (u y z) (B.pos y z)).trans
        (mul_le_mul_of_nonneg_right (B.cap y z) p)) (mul_nonneg (A.gp x y) (C.gp z x))
    · simp only [Law.right, Law.mul, C.gc, A.gr]
      exact le_of_eq (by ring)
  linarith only [eq, mul_le_mul_of_nonneg_left e1 h, mul_le_mul_of_nonneg_left e2 h, e3]

end Link
end PairExtension
