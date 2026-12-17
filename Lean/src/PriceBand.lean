import PriceKernelAt
import PriceTriangle
import PriceStrip

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Relative
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical
noncomputable section
variable {E K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K] {M : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) (P : Prism v.resPrime E) {X : ℝ} {D : ℕ}

abbrev Branch (E : Type) [Field E] [NumberField E] (D : ℕ) := Levels Gal(E/ℚ) D

def kernel (x y : Branch E D) :=
  bandKernel v.resPrime.val (shiftFee v) (sigmaFee v (parameter hζ v)) x y

def atLevel (X : ℝ) (S : Actual E) (t : ℝ) (x : Branch E D) :=
  sample v.resPrime.val X (S x.2) x.1.val t

omit [IsGalois ℚ E] in
theorem sigma_symm (w : 𝓞 E) (g h : Gal(E/ℚ)) : sigmaFee v w g h = sigmaFee v w h g := by
  have hiff : g*h⁻¹ ∈ inertia v.asIdeal ↔ h*g⁻¹ ∈ inertia v.asIdeal := by
    rw [← (inertia v.asIdeal).inv_mem_iff,mul_inv_rev,inv_inv]
  simp only [sigmaFee,hiff]
  split
  next he =>
    have hi := mult_inverse v.asIdeal w ⟨_,he⟩
    simp only [Subgroup.coe_inv,mul_inv_rev,inv_inv] at hi
    simp only [depth,hi]
  rfl

theorem kernel_symm (x y : Branch E D) : kernel hζ v x y = kernel hζ v y x := by
  rw [kernel,kernel,bandKernel,bandKernel,add_comm (upward _ _ x y)]
  congr 1
  unfold across
  split
  next he => rw [he,ite_eq_left rfl,sigma_symm]
  next he => rw [ite_eq_right (Ne.symm he)]

theorem kernel_zero (x : Branch E D) : kernel hζ v x x = 0 := by
  simp [kernel,bandKernel,upward,across,sigmaFee,depth_zero]

theorem short_contact (F G : JumpTest) (hx : 1 ≤ X) (hz : ∀ u, 0 < u → u < 1 → G.eval u = 0)
    {n : ℕ} (hn : X < n) : contact 1 X F.eval G.eval n = 0 := by
  apply intervalIntegral.integral_zero_ae
  filter_upwards with t ht
  rw [Set.uIoc_of_le hx] at ht
  have ht0 := zero_lt_one.trans ht.1
  have hn0 := zero_lt_one.trans_le (hx.trans hn.le)
  rw [hz _ (div_pos ht0 hn0) ((div_lt_one hn0).mpr (ht.2.trans_lt hn))]
  simp

theorem atPlace_long (S : Actual E) (hx : 1 ≤ X)
    (hz : ∀ g u, 0 < u → u < 1 → (S g).eval u = 0)
    (hd : Nat.log v.resPrime.val ⌊X⌋₊ ≤ D) :
    atPlace hζ 1 X S v.mathlib =
      (∑ k ∈ range D, ∑ h, ∑ g, shiftFee v (k+1) g h *
        contact 1 X (S h).eval (S g).eval (v.resPrime.val^(k+1))) +
      (∑ g, ∑ h, sigmaFee v (parameter hζ v) g h * contact 1 X (S g).eval (S h).eval 1) / 2 := by
  rw [atPlace_eq hζ v hx]
  congr 1
  refine sum_subset (range_mono hd) fun k _ hk => ?_
  have hn : X < (↑(v.resPrime.val^(k+1)) : ℝ) := by
    rw [← Nat.floor_lt (zero_le_one.trans hx)]
    exact (Nat.log_lt_iff_lt_pow v.resPrime.prop.one_lt (Nat.floor_pos.mpr hx).ne').mp
      (Nat.lt_succ_of_le (not_lt.mp (mt mem_range.mpr hk)))
  exact sum_eq_zero fun h _ => sum_eq_zero fun g _ => by
    rw [short_contact _ _ hx (hz g) hn,mul_zero]

theorem band_price (S : Actual E) (hx : 1 ≤ X)
    (hz : ∀ g u, 0 < u → u < 1 → (S g).eval u = 0)
    (hd : Nat.log v.resPrime.val ⌊X⌋₊ ≤ D) :
    Eval (1/(v.resPrime.val:ℝ)) 1
      (fun t => Scalar.contact (kernel hζ v (D:=D)) (atLevel v X S t))
      (atPlace hζ 1 X S v.mathlib) := by
  let p := v.resPrime.val
  have hp : p.Prime := v.resPrime.prop
  have hi : X < (p:ℝ)^(D+1) :=
    (ramDepth_lt hp X).trans_le (pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le)
      (Nat.succ_le_succ hd))
  have hs := Eval.sum (range D) (fun k hk => Eval.sum univ (fun h _ => Eval.sum univ
    (fun g _ => (strips hp X (S h) (S g) hx (hz g) (mem_range.mp hk) hi).mul
      (shiftFee v (k+1) g h))))
  have he := Eval.sum univ (fun g _ => Eval.sum univ (fun h _ =>
    (strips hp X (S g) (S h) hx (hz h) (Nat.zero_le _) hi).mul
      (sigmaFee v (parameter hζ v) g h)))
  simp only [Nat.add_zero,Nat.sub_zero,pow_zero] at he
  rw [atPlace_long hζ v S hx hz hd]
  change Eval _ _ (fun t => Scalar.contact
    (bandKernel (D:=D) p (shiftFee v) (sigmaFee v (parameter hζ v)))
    (levels (fun g s => sample p X (S g) s t))) _
  simp_rw [band_contact]
  refine ⟨hs.int.add (he.int.div_const _),?_⟩
  rw [intervalIntegral.integral_add hs.int (he.int.div_const _),
    intervalIntegral.integral_div,hs.val,he.val]

end
end Erdos137.Price
#print axioms Erdos137.Price.band_price
