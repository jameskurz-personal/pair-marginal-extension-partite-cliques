module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import Pair.Base

@[expose] public section
noncomputable section
namespace PairExtension

namespace Scalar
def F (a : ℝ) := (1+a)*(1-a)*(1-5*a+3*a^2)
def J (a : ℝ) := (1+a)^2*a^2
def p (a : ℝ) := a^2*((1-a)^2+(1+a)/3)
def q (a : ℝ) := a*(1-a)^2+(1+a)*a^3/3
def det (a : ℝ) := F a ^ 2 - J a ^ 2
def up (a : ℝ) := F a * p a + J a * q a
def down (a : ℝ) := F a * q a + J a * p a

variable {a : ℝ}

theorem combine (ha : 0 < a) (hs : 7*a ≤ 1) {P N m s H D U : ℝ}
    (e5 : ((1-a^2)-2*(1+a)*a)*P ≤ H - 2*(1+a)*m)
    (e7 : -D ≤ 2*((1-a^2)-(1+a)*a)*m + (1+a)^2*s + 3*(1+a)*a^2*P)
    (e6 : -U ≤ 3*((1-a^2)*(-s) + (1+a)*a^2*N)) :
    F a * P - J a * N ≤ (1-2*a)*(1-a)*H + (1-a)*D + (1+a)/3*U := by
  have h : 0 ≤ 1-2*a := by linarith
  have j : 0 ≤ 1-a := by linarith
  unfold F J
  linarith only [mul_le_mul_of_nonneg_left e5 (mul_nonneg h j),
    mul_le_mul_of_nonneg_left e7 j, mul_le_mul_of_nonneg_left e6
      (show 0 ≤ (1+a)/3 by positivity)]

theorem strict (ha : 0 < a) (hs : 7*a ≤ 1) : J a < F a := by
  have t : 0 ≤ 1-7*a := by linarith
  apply sub_pos.mp
  have e : F a - J a = (1+a)*((1-7*a)^3 + 15*a*(1-7*a)^2 +
      70*a^2*(1-7*a) + 94*a^3) := by unfold F J; ring
  rw [e]; positivity

theorem jp : 0 ≤ J a := by unfold J; positivity

theorem dp (ha : 0 < a) (hs : 7*a ≤ 1) : 0 < det a := by
  unfold det
  exact sub_pos.mpr (pow_lt_pow_left₀ (strict ha hs) jp (by decide))

theorem solve (ha : 0 < a) (hs : 7*a ≤ 1) {P N l : ℝ}
    (e : F a*P - J a*N ≤ l*p a) (f : F a*N - J a*P ≤ l*q a) :
    det a * P ≤ l * up a ∧ det a * N ≤ l * down a := by
  have h := jp.trans (strict ha hs).le
  unfold det up down
  constructor
  · linarith only [mul_le_mul_of_nonneg_left e h, mul_le_mul_of_nonneg_left f (jp (a := a))]
  · linarith only [mul_le_mul_of_nonneg_left e (jp (a := a)), mul_le_mul_of_nonneg_left f h]

set_option maxHeartbeats 800000 in
theorem safe (ha : 0 < a) (hs : 7*a ≤ 1) : 3 * down a < det a := by
  have t : 0 ≤ 1-7*a := by linarith
  have r : 0 < 1-2*a := by linarith
  apply sub_pos.mp
  have e : det a - 3*down a = (1+a)*(1-2*a)*((1-7*a)^6 +
      30*a*(1-7*a)^5 + 355*a^2*(1-7*a)^4 + 2066*a^3*(1-7*a)^3 +
      5906*a^4*(1-7*a)^2 + 6750*a^5*(1-7*a) + 696*a^6) := by
    unfold det down F J p q; ring
  rw [e]; positivity

/-- The next cap is 1 + c. Multiplying by the determinant avoids rational functions. -/
def Fits (a c : ℝ) : Prop := a * det a + 3*(1+a)*up a ≤ c * det a

set_option maxHeartbeats 1200000 in
theorem step (ha : 0 < a) (hs : 7*a ≤ 1) {b : ℝ} (hb : 0 < b)
    (loss : a*b ≤ 1-a*(4+7*a) ∨ (13*a ≤ 1 ∧ a*b ≤ 1-a*(9/2))) :
    Fits a (1/b) := by
  have r : 0 < 1-2*a := by linarith
  have hp : 0 ≤ F a := jp.trans (strict ha hs).le
  have u : 0 ≤ up a := by
    unfold up p q
    have h := jp (a := a)
    positivity
  have d := dp ha hs
  let w := a * det a + 3*(1+a)*up a
  have hw : 0 ≤ w := by unfold w; positivity
  unfold Fits
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hb]
  apply le_of_mul_le_mul_left _ ha
  rw [← mul_assoc, mul_right_comm a]
  rcases loss with h|⟨h₁,h⟩
  · refine (mul_le_mul_of_nonneg_right h hw).trans ?_
    have t : 0 ≤ 1-7*a := by linarith
    apply sub_nonneg.mp
    have e : a*det a - (1-a*(4+7*a))*w = a^3*(1+a)^2*(1-2*a)*
        ((1-7*a)^4 + 16*a*(1-7*a)^3 + 112*a^2*(1-7*a)^2 +
          512*a^3*(1-7*a) + 1204*a^4) := by
      unfold w det up F J p q; ring
    rw [e]; positivity
  · refine (mul_le_mul_of_nonneg_right h hw).trans ?_
    have t : 0 ≤ 1-13*a := by linarith
    apply sub_nonneg.mp
    have e : a*det a - (1-a*(9/2))*w = a^2*(1+a)^2*(1-2*a)*
        ((1-13*a)^4 + 34*a*(1-13*a)^3 + 386*a^2*(1-13*a)^2 +
          1518*a^3*(1-13*a) + 656*a^4)/2 := by
      unfold w det up F J p q; ring
    rw [e]; positivity

end Scalar
end PairExtension
