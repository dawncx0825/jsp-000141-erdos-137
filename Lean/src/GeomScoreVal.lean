import GeomScore
import OAI.NumberTheory.Beal.ScaledModel.Val
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/- S §A3, monomial scalars in a zoom. We allow deformation variables
   of negative individual score. Only the *total* score is required to
   be positive, so no reduction of D by itself occurs. -/
noncomputable section
namespace Erdos137.Relative.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss NumberField Filter Real MvPolynomial Finset
open scoped Topology Classical
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {L : ScaledModel v κ} {α : Type} {w : α → ℝ} {s : ℝ}

structure Chart (L : ScaledModel v κ) (w : α → ℝ) where
  x : L.I → α → L.B
  norm : ∀ᶠ i in L.u, ∀ j, (L.lab i).av (x i j) = exp (-(w j / L.b i))

namespace Chart
variable (T : Chart L w)

def monomial (d : α →₀ ℕ) (a : K) (i : L.I) := mon d (T.x i) * L.emb a

def reduced (d : α →₀ ℕ) (a : K) (j : L.ι) := L.red j (T.monomial d a j.1)

theorem norm_monomial (d : α →₀ ℕ) (a : K) :
    ∀ᶠ i in L.u, (L.lab i).av (T.monomial d a i) =
      exp (-(wt d w / L.b i)) * (v.abv a) ^ L.t i := by
  filter_upwards [T.norm] with i hi
  have h (j : α) : (L.lab i).av (T.x i j) = exp (((- (L.b i)⁻¹) • w) j) := by
    rw [hi,Pi.smul_apply, smul_eq_mul,div_eq_mul_inv,neg_mul,mul_comm]
  rw [monomial,map_mul,mon_radius h,map_smul,smul_eq_mul,neg_mul,inv_mul_eq_div,L.av_emb]

theorem integral (d : α →₀ ℕ) (a : K) (hd : 0 < wt d w) (ha : v.abv a ≤ 1) :
    ∀ᶠ i in L.u, T.monomial d a i ∈ (L.lab i).O := by
  filter_upwards [T.norm_monomial d a] with i hi
  apply (L.lab i).mem_O_of_lt
  rw [hi]
  refine (mul_le_of_le_one_right (exp_pos _).le
    (rpow_le_one (v.abv.nonneg _) ha (L.t_pos i).le)).trans_lt ?_
  exact exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hd (L.b_pos i)))

theorem value (d : α →₀ ℕ) (a : K) (hd : 0 < wt d w) (ha : v.abv a ≤ 1) (hne : a ≠ 0) :
    L.Val (T.reduced d a) (wt d w + κ * (-log (v.abv a))) := by
  have hp := v.abv.pos hne
  refine ⟨T.monomial d a, ?_, Eventually.of_forall (fun _ => rfl), ?_⟩
  · filter_upwards [T.integral d a hd ha,T.norm_monomial d a] with i hi he
    refine ⟨hi,fun h => ?_⟩
    rw [h,map_zero] at he
    exact (mul_pos (exp_pos _) (rpow_pos_of_pos hp _)).ne he
  · apply (tendsto_const_nhds (x := wt d w) |>.add (L.tendsto_bt.mul_const _)).congr'
    filter_upwards [T.norm_monomial d a] with i hi
    rw [hi,log_mul (exp_pos _).ne' (rpow_pos_of_pos hp _).ne',log_exp,log_rpow hp]
    have h := (L.b_pos i).ne'
    field_simp
    ring

theorem poly_value {P : MvPolynomial α K} (h : High w s P) (hs : 0 < s)
    (ha : ∀ d ∈ P.support, v.abv (P.coeff d) ≤ 1) (d : P.support) :
    ∃ c, s ≤ c ∧ L.Val (T.reduced d.val (P.coeff d.val)) c := by
  have hh := h _ d.property
  have hn := mem_support_iff.mp d.property
  have hi := ha _ d.property
  exact ⟨_,hh.trans (le_add_of_nonneg_right (mul_nonneg L.nonneg
    (neg_nonneg.mpr (log_nonpos (v.abv.nonneg _) hi)))),
    T.value _ _ (hs.trans_le hh) hi hn⟩

end Chart
end Erdos137.Relative.Cascade
#print axioms Erdos137.Relative.Cascade.Chart.poly_value
