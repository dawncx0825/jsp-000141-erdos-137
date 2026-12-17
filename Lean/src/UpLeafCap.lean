import UpBulk
namespace Erdos137.Up
open NumberField Real Filter Finset Erdos137.Price Erdos137.Relative.Joint Erdos137.Shift
open scoped Topology Classical
noncomputable section

theorem rms_max {Y R : ℝ} (h : 1 ≤ Y) (hr : log Y ≤ R) (b : ℕ) :
    log (1+Y^2*b)/2 ≤ R + log (1+(b:ℝ))/2 := by
  have hY : 0 < Y := zero_lt_one.trans_le h
  have he : 1+Y^2*b ≤ Y^2*(1+(b:ℝ)) := by nlinarith
  have h₁ := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity),log_pow] at h₁
  norm_num at h₁
  linarith

theorem affine_cap {x k a b e : ℝ} (hx : 0 ≤ x) (hk : |a|+|b|+1 ≤ k)
    (he : |e| ≤ 1) : |a*x+b+e| ≤ k*(1+x) := by
  apply (abs_add_le ..).trans
  apply (add_le_add (abs_add_le ..) he).trans
  rw [abs_mul,abs_of_nonneg hx]
  nlinarith [abs_nonneg a,abs_nonneg b]

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  {M X Z : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  {I : Type} [Fintype I] (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
  (A : Arrangement hζ V U fee D)

theorem leaf_cap (ht : 1 ≤ t) :
    ∃ K y : ℝ, 0 ≤ K ∧ 1 ≤ y ∧ ∀ i l {κ : ℝ} (hk : 0 < κ) {Y R : ℝ},
      y ≤ Y → log Y ≤ R →
      |leafToll A.m ((D i).V l) (portion_pos l) hk Y| ≤ K*(1+R) := by
  let P := fun i l => packet hζ 1 t ((D i).V l)
  let a := fun i l => (portion l)⁻¹ * (P i l).R
  let b := fun i l => (portion l)⁻¹ * ((P i l).R * (archConstant/2) + (P i l).A)
  let f := fun x : I × Parts X Z => |a x.1 x.2|+|b x.1 x.2|+1
  obtain ⟨k,hk⟩ := (Set.finite_range f).bddAbove
  have hu : ∀ᶠ Y : ℝ in atTop, ∀ i l, |remainderFee hζ A.m ((D i).V l) (portion l) Y| ≤ 1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
    have h := (fee_limit hζ A.m ((D i).V l) (portion l)).abs
    rw [abs_zero] at h
    exact (h.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h' => le_of_lt h'
  obtain ⟨y,hy⟩ := eventually_atTop.1 (hu.and (eventually_ge_atTop 1))
  refine ⟨max k 0,y,le_max_right ..,(hy y le_rfl).2,?_⟩
  intro i l κ hκ Y R hY hR
  have hk' : |a i l|+|b i l|+1 ≤ max k 0 :=
    le_trans (hk (Set.mem_range_self (f:=f) (i,l))) (le_max_left ..)
  have h := affine_cap (log_nonneg (hy Y hY).2) hk' ((hy Y hY).1 i l)
  rw [leafToll_eq hζ A.m _ (portion_pos l) (A.bits i l) ((D i).bit l) ht hκ]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hR) (le_max_right k 0))
  convert h using 2
  unfold a b P
  ring

end
end Erdos137.Up
#print axioms Erdos137.Up.rms_max
#print axioms Erdos137.Up.leaf_cap
