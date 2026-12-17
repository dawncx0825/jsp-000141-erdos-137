import ScalarFrameCarryProduct
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


structure Gradient where
  base : ℝ
  depth : ℕ
  step : ℝ
  bonus : ℝ
  slack : ℝ
  span : ℝ
  pos : 0 ≤ bonus
  pos' : bonus ≤ step
  slack_pos : 0 ≤ slack

namespace Gradient
variable (g : Gradient) {i j d : ℕ} {a b : Bool}
def Capped (d i : ℕ) (a : Bool) :=
  g.step * 2^d * i ≤ g.span ∧ (a = true → 0 < i)

def temp (d i : ℕ) (a : Bool) :=
  g.base - (g.depth - (d:ℝ))*g.slack -
    g.step * 2^d * i + if a then g.bonus * 2^d else 0

theorem capped_add (hi : g.Capped (d+1) i a) (hj : g.Capped (d+1) j b) :
    g.Capped d (i+j) (a || b) := by
  constructor
  · push_cast
    have h := hi.1
    have h' := hj.1
    rw [pow_succ] at h h'
    linarith only [h,h']
  intro h
  simp only [Bool.or_eq_true] at h
  rcases h with h|h
  · have := hi.2 h; omega
  have := hj.2 h; omega

theorem temp_bounds (hi : g.Capped d i a) :
    g.base - (g.depth - (d:ℝ))*g.slack - g.span ≤ g.temp d i a ∧
    g.temp d i a ≤ g.base - (g.depth - (d:ℝ))*g.slack := by
  have hp := g.pos
  have hq := hp.trans g.pos'
  have hi₁ := hi.1
  unfold temp
  cases a
  · simp only [Bool.false_eq_true,ite_false,add_zero]
    exact ⟨sub_le_sub_left hi₁ _,sub_le_self _ (by positivity)⟩
  simp only [ite_true]
  have h₁ : (1:ℝ) ≤ i := by exact_mod_cast hi.2 rfl
  have h₂ : g.bonus * 2^d ≤ g.step * 2^d * i := calc
    _ ≤ g.step * 2^d := mul_le_mul_of_nonneg_right g.pos' (by positivity)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) h₁
  exact ⟨by linarith only [hi₁,show (0:ℝ) ≤ g.bonus*2^d by positivity],by linarith⟩

theorem midtemp (θ : Angle) (hθ : θ.η/2 * g.span ≤ g.slack)
    (hi : g.Capped (d+1) i a) (hj : g.Capped (d+1) j b) :
    g.temp d (i+j) (a || b) ≤
      interpolate θ (g.temp (d+1) i a) (g.temp (d+1) j b) := by
  obtain ⟨hi₁,hi₂⟩ := g.temp_bounds hi
  obtain ⟨hj₁,hj₂⟩ := g.temp_bounds hj
  have hh : |g.temp (d+1) i a - g.temp (d+1) j b| ≤ g.span :=
    abs_le.mpr ⟨by linarith only [hi₁,hj₂],by linarith only [hi₂,hj₁]⟩
  refine le_trans (b:= (g.temp (d+1) i a + g.temp (d+1) j b)/2 - g.slack) ?_
    (sub_le_sub_left ((mul_le_mul_of_nonneg_left hh (half_pos θ.pos).le).trans hθ) _)
  have hp : 0 ≤ g.bonus * 2^d := mul_nonneg g.pos (by positivity)
  cases a <;> cases b <;> simp [temp,pow_succ] <;> linarith only [hp]

theorem lower (h : ℝ) (hpay : h + g.depth*g.slack ≤ g.bonus)
    (hi : i < j ∨ i = j ∧ a = true) :
    g.base + h - g.step*j ≤ g.temp 0 i a := by
  have hs := g.pos.trans g.pos'
  simp [temp]
  rcases hi with hi|⟨rfl,rfl⟩
  · have hj : (i:ℝ)+1 ≤ j := by exact_mod_cast hi
    cases a <;> simp <;> linarith [g.pos,g.pos',mul_le_mul_of_nonneg_left hj hs]
  simp
  linarith
end Gradient

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
