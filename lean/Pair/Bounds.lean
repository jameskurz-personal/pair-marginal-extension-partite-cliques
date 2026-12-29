module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import Pair.Integrals

@[expose] public section
noncomputable section
namespace PairExtension
namespace Link

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {μ : Law X} {ν : Law Y} {ρ : Law Z} {a : ℝ}
variable (A : Link μ ν a) (B : Link ν ρ a) (C : Link ρ μ a)
  (f : X → Y → ℝ) (g : Y → Z → ℝ) (i : Z → X → ℝ)

structure Box (P m : ℝ) : Prop where
  pos : 0 ≤ P
  u : ∀ x y, f x y ≤ P
  v : ∀ y z, g y z ≤ P
  w : ∀ z x, i z x ≤ P
  mx : ∀ x, m ≤ A.s f x
  my : ∀ y, m ≤ B.s g y
  mz : ∀ z, m ≤ C.s i z

structure Extreme (P m : ℝ) : Prop extends Box A B C f g i P m where
  top : P = 0 ∨ (∃ x y, f x y = P) ∨ (∃ y z, g y z = P) ∨ (∃ z x, i z x = P)
  bot : (∃ x, A.s f x = m) ∨ (∃ y, B.s g y = m) ∨ (∃ z, C.s i z = m)

theorem extremes : ∃ P m, Extreme A B C f g i P m := by
  classical
  let u : Option ((X × Y) ⊕ (Y × Z) ⊕ (Z × X)) → ℝ
    | none => 0
    | some (.inl (x,y)) => f x y
    | some (.inr (.inl (y,z))) => g y z
    | some (.inr (.inr (z,x))) => i z x
  let v : X ⊕ Y ⊕ Z → ℝ
    | .inl x => A.s f x
    | .inr (.inl y) => B.s g y
    | .inr (.inr z) => C.s i z
  have := μ.inhabited
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  obtain ⟨q,_,hq⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  simp only [Finset.mem_univ, forall_const] at hp hq
  refine ⟨u p,v q,⟨hp none, fun x y => hp (some (.inl (x,y))),
    fun y z => hp (some (.inr (.inl (y,z)))),fun z x => hp (some (.inr (.inr (z,x)))),
    fun x => hq (.inl x),fun y => hq (.inr (.inl y)),fun z => hq (.inr (.inr z))⟩,?_,?_⟩
  · rcases p with _|⟨⟨x,y⟩|⟨y,z⟩|⟨z,x⟩⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨x,y,rfl⟩)
    · exact .inr (.inr (.inl ⟨y,z,rfl⟩))
    · exact .inr (.inr (.inr ⟨z,x,rfl⟩))
  · rcases q with x|y|z
    · exact .inl ⟨x,rfl⟩
    · exact .inr (.inl ⟨y,rfl⟩)
    · exact .inr (.inr ⟨z,rfl⟩)

variable {A B C f g i} {l P m : ℝ}

theorem Box.rot (b : Box A B C f g i P m) : Box B C A g i f P m :=
  ⟨b.pos,b.v,b.w,b.u,b.my,b.mz,b.mx⟩

theorem Solution.means (d : Solution A B C f g i l) : μ.E (A.s f) = ν.E (B.s g) := by
  rw [mean,d.sy]

theorem Solution.row (d : Solution A B C f g i l) (x : X) :
    inc A B C f x + rev A B C i x + opp A B C g x = l * A.s (rhs B C) x := by
  rw [← splitRow]
  unfold s
  rw [← Law.mul]
  apply ν.cong; intro y
  rw [d.xy]; ring

theorem incMeanBound (b : Box A B C f g i P m) :
    μ.E (inc A B C f) ≤ (1-a^2)*μ.E (A.s f) + (1+a)*a^2*P := by
  rw [← Law.mul, ← μ.const ((1+a)*a^2*P), ← Law.add]
  exact μ.mono (incBound b.pos b.u)

/-- Equation (6) with denominators cleared. -/
theorem meanBound (d : Solution A B C f g i l) (b : Box A B C f g i P m)
    {D : ℝ} (err : ∀ t : ℝ, -a^3 ≤ t → t ≤ a^2 → -D ≤ l*t) :
    -D ≤ 3*((1-a^2)*μ.E (A.s f) + (1+a)*a^2*P) := by
  have e : -D ≤ μ.E (fun x => inc A B C f x + rev A B C i x + opp A B C g x) := by
    apply μ.lower; intro x
    rw [d.row]; exact err _ (rhsBounds A B C x).1 (rhsBounds A B C x).2
  rw [Law.add, Law.add, revMean, oppMean] at e
  have h := incMeanBound b.rot
  have k := incMeanBound b.rot.rot
  rw [← d.means] at h
  rw [← d.rot.means, ← d.means] at k
  linarith only [e,h,k,incMeanBound b]

theorem rowBound (ha : 0 < a) (d : Solution A B C f g i l) (b : Box A B C f g i P m)
    {D : ℝ} (err : ∀ t : ℝ, -a^3 ≤ t → t ≤ a^2 → -D ≤ l*t)
    (x : X) (hx : A.s f x = m) :
    -D ≤ 2*((1-a^2)-(1+a)*a)*m + (1+a)^2 * μ.E (A.s f) + 3*(1+a)*a^2*P := by
  have e := err _ (rhsBounds A B C x).1 (rhsBounds A B C x).2
  rw [← d.row] at e
  have r := revBound (A := A) (B := B) (C := C) b.pos b.w x
  rw [← d.sx,hx] at r
  have o := oppBound (A := A) (C := C) (B := B) ha b.pos b.v b.my (by rw [← d.sz]; exact b.mz) x
  rw [← d.means] at o
  have j := incBound (A := A) (B := B) (C := C) b.pos b.u x
  rw [hx] at j
  linarith only [e,r,o,j]

/-- Equation (7) at the vertex attaining the smallest row mean. -/
theorem minBound (ha : 0 < a) (d : Solution A B C f g i l) (b : Extreme A B C f g i P m)
    {D : ℝ} (err : ∀ t : ℝ, -a^3 ≤ t → t ≤ a^2 → -D ≤ l*t) :
    -D ≤ 2*((1-a^2)-(1+a)*a)*m + (1+a)^2 * μ.E (A.s f) + 3*(1+a)*a^2*P := by
  rcases b.bot with ⟨x,hx⟩|⟨y,hy⟩|⟨z,hz⟩
  · exact rowBound ha d b.toBox err x hx
  · rw [d.means]; exact rowBound ha d.rot b.toBox.rot err y hy
  · rw [d.means,d.rot.means]; exact rowBound ha d.rot.rot b.toBox.rot.rot err z hz


theorem pairBound (ha : 0 < a) (d : Solution A B C f g i l) (b : Box A B C f g i P m)
    {H : ℝ} (err : ∀ t : ℝ, -a ≤ t → t ≤ a^2 → l*t ≤ H)
    (x : X) (y : Y) (e : f x y = P) :
    ((1-a^2)-2*(1+a)*a)*P ≤ H - 2*(1+a)*m := by
  have h : 0 ≤ 1+a := by linarith
  have j : ρ.E (fun z => B.w y z * C.w z x) * P +
      (1+a)*B.s g y + (1+a)*C.t i x -
      ((1+a)*ρ.E (fun z => C.gap z x) + (1+a)*ρ.E (B.gap y))*P ≤ edge B C f g i x y := by
    unfold s t edge
    rw [e]
    simp only [← Law.mul, ← Law.add, ← Law.right, ← Law.sub]
    apply ρ.mono; intro z
    have e1 := (mul_le_mul_of_nonneg_left (b.v y z) (mul_nonneg (B.pos y z) (C.gp z x))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (B.cap y z) (C.gp z x)) b.pos)
    have e2 := (mul_le_mul_of_nonneg_left (b.w z x) (mul_nonneg (C.pos z x) (B.gp y z))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (C.cap z x) (B.gp y z)) b.pos)
    unfold gap at *
    linarith only [e1,e2]
  rw [common, C.gc, B.gr, ← d.sx, d.xy] at j
  linarith only [j,err _ (pairBounds B C x y).1 (pairBounds B C x y).2,
    mul_nonneg (op B C y x) b.pos, mul_le_mul_of_nonneg_left (b.mx x) h,
    mul_le_mul_of_nonneg_left (b.my y) h]

/-- Also used with all corrections negated, where this says N = 0 implies M ≥ 0. -/
theorem zeroCase (b : Box A B C f g i P m) (e : P = 0) : m ≤ 0 := by
  obtain ⟨x⟩ := μ.inhabited
  exact (b.mx x).trans (ν.upper fun y =>
    mul_nonpos_of_nonneg_of_nonpos (A.pos x y) ((b.u x y).trans_eq e))

/-- Equation (5), including the possibility that all corrections are nonpositive. -/
theorem maxBound (ha : 0 < a) (d : Solution A B C f g i l) (b : Extreme A B C f g i P m)
    {H : ℝ} (hH : 0 ≤ H) (err : ∀ t : ℝ, -a ≤ t → t ≤ a^2 → l*t ≤ H) :
    ((1-a^2)-2*(1+a)*a)*P ≤ H - 2*(1+a)*m := by
  rcases b.top with e|⟨x,y,h⟩|⟨y,z,h⟩|⟨z,x,h⟩
  · rw [e,mul_zero]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (zeroCase b.toBox e)).trans hH)
  · exact pairBound ha d b.toBox err x y h
  · exact pairBound ha d.rot b.toBox.rot err y z h
  · exact pairBound ha d.rot.rot b.toBox.rot.rot err z x h

end Link
end PairExtension
