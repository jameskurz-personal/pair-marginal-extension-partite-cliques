module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import Pair.Bounds
public import Pair.Scalar

@[expose] public section
noncomputable section
namespace PairExtension
namespace Link

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {μ : Law X} {ν : Law Y} {ρ : Law Z} {a : ℝ}
variable (A : Link μ ν a) (B : Link ν ρ a) (C : Link ρ μ a)
  (f : X → Y → ℝ) (g : Y → Z → ℝ) (i : Z → X → ℝ)

variable {A B C f g i} {l P m : ℝ}

open Scalar

/-- Eliminate the row minimum and common mean using (5), (7), and (6) in that order. -/
theorem directed (ha : 0 < a) (hs : 7*a ≤ 1) (d : Solution A B C f g i l)
    {N n H D U : ℝ} (b : Extreme A B C f g i P m) (c : Extreme A B C (-f) (-g) (-i) N n)
    (hH : 0 ≤ H) (r : ∀ t : ℝ, -a ≤ t → t ≤ a^2 → l*t ≤ H)
    (u : ∀ t : ℝ, -a^3 ≤ t → t ≤ a^2 → -D ≤ l*t)
    (v : ∀ t : ℝ, -a^3 ≤ t → t ≤ a^2 → -U ≤ -l*t) :
    F a * P - J a * N ≤ (1-2*a)*(1-a)*H + (1-a)*D + (1+a)/3*U := by
  have e := meanBound d.neg c.toBox v
  have k : μ.E (A.s (-f)) = -μ.E (A.s f) := by
    rw [← Law.neg]; apply μ.cong; intro x; simp [s, Law.neg]
  rw [k] at e
  exact combine ha hs (maxBound ha d b hH r) (minBound ha d b u) e

/-- Equation (8) for both signs. In the second application the minimum is minus the
maximum of the original row means. -/
theorem estimates (ha : 0 < a) (hs : 7*a ≤ 1) (d : Solution A B C f g i l) (hl : 0 ≤ l)
    {N n : ℝ} (b : Extreme A B C f g i P m) (c : Extreme A B C (-f) (-g) (-i) N n) :
    det a * P ≤ l * up a ∧ det a * N ≤ l * down a := by
  apply solve ha hs
  · have e := directed ha hs d b c (H := l*a^2) (D := l*a^3) (U := l*a^2)
      (by positivity) (fun _ _ h => mul_le_mul_of_nonneg_left h hl)
      (fun _ h _ => by simpa using mul_le_mul_of_nonneg_left h hl)
      (fun _ _ h => by simpa using neg_le_neg (mul_le_mul_of_nonneg_left h hl))
    exact e.trans_eq (by unfold p; ring)
  · have b' : Extreme A B C (- -f) (- -g) (- -i) P m := by simpa
    have e := directed ha hs d.neg c b' (H := l*a) (D := l*a^2) (U := l*a^3)
      (by positivity) (fun _ h _ => by simpa using neg_le_neg (mul_le_mul_of_nonneg_left h hl))
      (fun _ _ h => by simpa using neg_le_neg (mul_le_mul_of_nonneg_left h hl))
      (fun _ h _ => by simpa using mul_le_mul_of_nonneg_left h hl)
    exact e.trans_eq (by unfold q; ring)

variable (A B C)
theorem injective (ha : 0 < a) (hs : 7*a ≤ 1) : Function.Injective (L A B C) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  have d := asSolution (l := 0) (hb.trans (zero_smul ℝ (goal A B C)).symm)
  obtain ⟨P,m,e⟩ := extremes A B C b.val.1 b.val.2.1 b.val.2.2
  obtain ⟨N,n,k⟩ := extremes A B C (-b.val.1) (-b.val.2.1) (-b.val.2.2)
  obtain ⟨h,j⟩ := estimates ha hs d le_rfl e k
  have hP : P ≤ 0 := le_of_mul_le_mul_left (by simpa using h) (dp ha hs)
  have hN : N ≤ 0 := le_of_mul_le_mul_left (by simpa using j) (dp ha hs)
  apply Subtype.ext
  change b.val = (0 : Triple X Y Z)
  refine Prod.ext (funext fun x => funext fun y => ?_)
    (Prod.ext (funext fun y => funext fun z => ?_) (funext fun z => funext fun x => ?_))
  · exact le_antisymm ((e.u x y).trans hP) (neg_nonpos.mp ((k.u x y).trans hN))
  · exact le_antisymm ((e.v y z).trans hP) (neg_nonpos.mp ((k.v y z).trans hN))
  · exact le_antisymm ((e.w z x).trans hP) (neg_nonpos.mp ((k.w z x).trans hN))

/-- Finite dimensionality of the submodule V converts the homogeneous estimate into existence. -/
theorem existsSolution (ha : 0 < a) (hs : 7*a ≤ 1) :
    ∃ f g i, Solution A B C f g i 1 := by
  have sur := LinearMap.injective_iff_surjective.mp (injective A B C ha hs)
  obtain ⟨b,h⟩ := sur ((1 : ℝ) • goal A B C : V A B C)
  exact ⟨_,_,_,asSolution (l := 1) h⟩

variable {A B C}
theorem marginal (d : Solution A B C f g i 1) (x : X) (y : Y) :
    ρ.E (fun z => B.w y z * C.w z x * (1+f x y+g y z+i z x)) = 1 := by
  have e := d.xy x y
  unfold edge rhs at e
  rw [one_mul, eq_sub_iff_add_eq, ← Law.add] at e
  refine Eq.trans (ρ.cong ?_) e
  intro z; ring

variable (A B C)
def next (x : X) : Law Y :=
  ⟨fun y => ν.mass y * A.w x y, fun y => mul_nonneg (ν.pos y) (A.pos x y), A.row x⟩

def prev (x : X) : Law Z :=
  ⟨fun z => ρ.mass z * C.w z x, fun z => mul_nonneg (ρ.pos z) (C.pos z x), C.col x⟩

/-- Conditional pair laws with fixed one-coordinate laws, even at zero atoms. -/
theorem triangle (ha : 0 < a) (hs : 7*a ≤ 1) {c : ℝ} (hc : Fits a c) :
    ∃ W : ∀ x, Link (A.next x) (C.prev x) c,
      ∀ y z, μ.E (fun x => A.w x y * C.w z x * (W x).w y z) = B.w y z := by
  obtain ⟨f,g,i,d⟩ := existsSolution A B C ha hs
  obtain ⟨P,m,e⟩ := extremes A B C f g i
  obtain ⟨N,n,k⟩ := extremes A B C (-f) (-g) (-i)
  obtain ⟨h,j⟩ := estimates ha hs d zero_le_one e k
  rw [one_mul] at h j
  have hn : 3*N < 1 := by
    apply lt_of_mul_lt_mul_left _ (dp ha hs).le
    linarith only [j,safe ha hs]
  have hp : (1+a)*(1+3*P) ≤ 1+c := by
    apply le_of_mul_le_mul_left _ (dp ha hs)
    unfold Fits at hc
    linarith only [hc,mul_le_mul_of_nonneg_left h (show 0 ≤ 1+a by positivity)]
  let w := fun x y z => B.w y z * (1+f x y+g y z+i z x)
  have pos (x y z) : 0 ≤ 1+f x y+g y z+i z x := by
    have u := k.u x y
    have v := k.v y z
    have t := k.w z x
    simp only [Pi.neg_apply] at u v t
    linarith only [u,v,t,hn]
  refine ⟨fun x => ⟨w x, fun y z => mul_nonneg (B.pos y z) (pos x y z), ?_, ?_, ?_⟩, ?_⟩
  · intro y z
    exact (mul_le_mul (B.cap y z) (show 1+f x y+g y z+i z x ≤ 1+3*P by
      linarith only [e.u x y,e.v y z,e.w z x]) (pos x y z) (by positivity)).trans hp
  · intro y
    refine Eq.trans ?_ (marginal d x y)
    unfold prev Law.E w
    apply Finset.sum_congr rfl; intro z _; ring
  · intro z
    refine Eq.trans ?_ (marginal d.rot.rot z x)
    unfold next Law.E w
    apply Finset.sum_congr rfl; intro y _; ring
  · intro y z
    have eq := marginal d.rot y z
    refine Eq.trans ?_ ((congrArg (B.w y z * ·) eq).trans (mul_one _))
    rw [← Law.mul]
    apply μ.cong; intro x
    change A.w x y * C.w z x * w x y z = _
    unfold w; ring

end Link
end PairExtension
