module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import Pair.Base

@[expose] public section
noncomputable section
namespace PairExtension
namespace Link

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {μ : Law X} {ν : Law Y} {ρ : Law Z} {a : ℝ}
variable (A : Link μ ν a) (B : Link ν ρ a) (C : Link ρ μ a)
  (f : X → Y → ℝ) (g : Y → Z → ℝ) (i : Z → X → ℝ)

/-- The XY coordinate of the triangle operator. The other two coordinates use cyclic rotation. -/
def edge (x : X) (y : Y) :=
  ρ.E fun z => B.w y z * C.w z x * (f x y + g y z + i z x)

def rhs (x : X) (y : Y) := 1 - ρ.E fun z => B.w y z * C.w z x

theorem balance (x : X) : A.s (edge B C f g i) x = C.t (edge A B i f g) x := by
  unfold s t edge
  simp only [← Law.mul]
  rw [Law.swap]
  apply ρ.cong; intro z
  apply ν.cong; intro y
  ring

theorem target (x : X) : A.s (rhs B C) x = C.t (rhs A B) x := by
  unfold s t rhs
  simp only [mul_sub, mul_one, Law.sub, A.row, C.col, ← Law.mul]
  rw [Law.swap]
  congr 1
  apply ρ.cong; intro z
  apply ν.cong; intro y
  ring

abbrev Triple (X Y Z : Type) :=
  (X → Y → ℝ) × (Y → Z → ℝ) × (Z → X → ℝ)

/-- All three pair functions obey weighted row consistency. We impose the equations even on
zero-density pairs, so the proof never divides by a pair density. -/
def V : Submodule ℝ (Triple X Y Z) where
  carrier := {b | A.s b.1 = C.t b.2.2 ∧ B.s b.2.1 = A.t b.1 ∧ C.s b.2.2 = B.t b.2.1}
  zero_mem' := by simp [s, t, funext_iff]
  add_mem' := by
    rintro u v ⟨u₁,u₂,u₃⟩ ⟨v₁,v₂,v₃⟩
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Pi.add_apply, s, t, mul_add,
      Law.add, funext_iff] at *
    exact ⟨fun x => congrArg₂ (· + ·) (u₁ x) (v₁ x),
      fun y => congrArg₂ (· + ·) (u₂ y) (v₂ y), fun z => congrArg₂ (· + ·) (u₃ z) (v₃ z)⟩
  smul_mem' := by
    rintro c u ⟨u₁,u₂,u₃⟩
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      s, t, mul_left_comm _ c, Law.mul, funext_iff] at *
    exact ⟨fun x => congrArg (c * ·) (u₁ x),
      fun y => congrArg (c * ·) (u₂ y), fun z => congrArg (c * ·) (u₃ z)⟩

/-- The weighted marginal of the signed correction agrees across partners by balance. -/
def L : V A B C →ₗ[ℝ] V A B C where
  toFun b := ⟨(edge B C b.val.1 b.val.2.1 b.val.2.2,
               edge C A b.val.2.1 b.val.2.2 b.val.1,
               edge A B b.val.2.2 b.val.1 b.val.2.1),
    funext (balance A B C _ _ _), funext (balance B C A _ _ _), funext (balance C A B _ _ _)⟩
  map_add' u v := by
    apply Subtype.ext
    ext <;> simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      edge, ← Law.add] <;> apply Law.cong <;> intro <;> ring
  map_smul' c u := by
    apply Subtype.ext
    ext <;> simp only [Submodule.coe_smul_of_tower, Prod.smul_fst, Prod.smul_snd,
      Pi.smul_apply, RingHom.id_apply, smul_eq_mul, edge, ← Law.mul] <;>
      apply Law.cong <;> intro <;> ring

def goal : V A B C := ⟨(rhs B C, rhs C A, rhs A B),
  funext (target A B C), funext (target B C A), funext (target C A B)⟩

/-- Row consistency and the three equations (4) with common parameter l. -/
structure Solution (l : ℝ) : Prop where
  sx : A.s f = C.t i
  sy : B.s g = A.t f
  sz : C.s i = B.t g
  xy : ∀ x y, edge B C f g i x y = l * rhs B C x y
  yz : ∀ y z, edge C A g i f y z = l * rhs C A y z
  zx : ∀ z x, edge A B i f g z x = l * rhs A B z x

variable {A B C f g i} {l : ℝ}
theorem Solution.rot (d : Solution A B C f g i l) : Solution B C A g i f l :=
  ⟨d.sy,d.sz,d.sx,d.yz,d.zx,d.xy⟩

theorem Solution.neg (d : Solution A B C f g i l) :
    Solution A B C (-f) (-g) (-i) (-l) := by
  have n {U V : Type} [Fintype U] [Fintype V] {σ : Law U} {τ : Law V}
      (D : Link σ τ a) (u : U → V → ℝ) :
      D.s (-u) = - D.s u ∧ D.t (-u) = - D.t u := by
    simp [s,t,funext_iff,Law.neg]
  refine ⟨by rw [(n _ _).1,(n _ _).2,d.sx], by rw [(n _ _).1,(n _ _).2,d.sy],
    by rw [(n _ _).1,(n _ _).2,d.sz], ?_, ?_, ?_⟩
  all_goals
    intro x y
    rw [neg_mul]
    first | rw [← d.xy] | rw [← d.yz] | rw [← d.zx]
    unfold edge
    rw [← Law.neg]
    apply Law.cong
    intro
    simp only [Pi.neg_apply]
    ring

theorem asSolution {b : V A B C} (e : L A B C b = l • goal A B C) :
    Solution A B C b.val.1 b.val.2.1 b.val.2.2 l := by
  obtain ⟨p,q,r⟩ := b.property
  exact ⟨p,q,r,fun x y => congrArg (fun u : V A B C => u.val.1 x y) e,
    fun y z => congrArg (fun u : V A B C => u.val.2.1 y z) e,
    fun z x => congrArg (fun u : V A B C => u.val.2.2 z x) e⟩
end Link
end PairExtension
