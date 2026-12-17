import UpChebPriceSparse
import PriceOldGain
namespace Erdos137.PrimeSplit
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Filter Real Finset NumberField Erdos137.Up Erdos137.Price
open NeutralSubstitution (logBand logBand_lo logBand_hi)
open scoped Topology Classical
noncomputable section

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {b : ℝ} (m : Mesh b) (V : Actual E) (σ : Gal(E/ℚ))
    {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)

open ProbeCalculus Cone WindowPrice Profile
open NeutralSubstitution (prime_pos prime_log_pos)
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
   {x : X → 𝓞 E} (hx : A.Typed I x) {κ c H : ℝ} (hk : 0 < κ) (hc : 0 < c)
   {v : FinPlace E} {D : Band}


theorem scaled_inRange {p : Nat.Primes} {B : Band} {d : ℝ} (hd : 0 < d)
    (h : inRange B D p) (r : ℝ) (hr : p.val * r ∈ D.scale d hd) :
    r ∈ B.scale d hd := by
  rw [Band.mem_scale,mul_div_assoc] at hr
  rw [Band.mem_scale]
  exact ⟨h.1.trans ((div_le_iff₀' (prime_pos p)).mpr hr.1),
    ((lt_div_iff₀' (prime_pos p)).mpr hr.2).trans h.2⟩

def previous (H : ℝ) (D : Band) :=
  Test.win (Win.marker I (fun y => σ • x y) (hx.post (fun z => σ • z)))
    (D.scale (c*κ) (mul_pos hc hk)) H

variable {m V σ}
theorem earns.charge {r : ℝ} (hr : earns m V σ D v r) (lower : Jets.Lower E)
    (hu : v.abv (discr E) = 1) (hh : 0 ≤ H)
    (ht : log v.resPrime.val ≤ v.resPrime.val * c * H) :
    WarmUB v κ (previous σ hx hk hc H D) (leafWindows hx m V hk hc H)
      (I.mass * (D.len * H - r/c)) := by
  rcases hr with rfl|⟨rfl,g,i,hi,hf,hB⟩
  · intro L
    rw [previous,Test.read_win,Win.slope_one (w:=Win.marker _ _ _) rfl,zero_div,sub_zero]
    have h := (Win.marker I (fun y => σ • x y) (hx.post (fun z => σ • z))).read_ub_bot
      L (D:=D.scale (c*κ) (mul_pos hc hk)) hh le_rfl
    rw [Band.len_scale,zero_mul,add_zero] at h
    exact h.mono le_rfl bot_le
  have hp : (v.resPrime.val:ℝ) ≤ D.lo :=
    (one_le_div (prime_pos v.resPrime)).mp ((m.ge _ i.property).trans hB.1)
  have hH : κ * log v.resPrime.val ≤ (D.scale (c*κ) (mul_pos hc hk)).lo * H := by
    rw [Band.lo_scale]
    refine (mul_le_mul_of_nonneg_left ht hk.le).trans ?_
    rw [show κ * (v.resPrime.val * c * H) = c * κ * v.resPrime.val * H by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (mul_pos hc hk).le) hh
  have h := old_gain lower hk hu hH (scaled_inRange (mul_pos hc hk) hB) hH hh
    (hx.post (fun z => σ • z)) (hx.post (fun z => g • z))
    (fun y => by simp only [Function.comp_apply,hf,← mul_smul,inv_mul_cancel_right])
  rw [Band.len_scale,Band.width_scale,show κ * log v.resPrime.val * (D.width / (c*κ)) =
    log v.resPrime.val * D.width / c by field_simp] at h
  intro L
  refine (h L).mono le_rfl ?_
  refine Read.le_iff.mpr fun W z hz => ?_
  simp only [leafWindows,Test.read_sum,World.sees_finset_sup,mem_univ,forall_true_left] at hz
  exact (hz.2 g).2 i hi

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.earns.charge
