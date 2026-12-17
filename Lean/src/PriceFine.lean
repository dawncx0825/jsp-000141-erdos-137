import PriceMerge
namespace Erdos137.Price
open OAI.NumberTheory.Beal Finset
open scoped Classical
noncomputable section

theorem len_le_end (D : Band) : D.len ≤ D.width * D.hi := by
  have hl := D.pos
  have hh := D.hi_pos
  rw [Band.len,Band.width]
  refine (Real.log_le_sub_one_of_pos (div_pos hh hl)).trans_eq ?_
  field_simp

theorem fine_bands (W : Band) {ε mass : ℝ} (hε : 0 < ε) (hm : 0 ≤ mass)
    (gain : ℝ) :
    ∃ (s : Finset ℕ) (D : ℕ → Band),
      (∀ i ∈ s, D i ≤ W) ∧
      (s : Set ℕ).Pairwise (fun i j => Disjoint (↑(D i) : Set ℝ) (D j)) ∧
      W.width * (gain - ε) + W.len * mass ≤
        ∑ i ∈ s, (D i).width * (gain + (D i).lo * mass) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((W.hi - W.lo)*mass/ε)
  have h₀ : 0 < (n:ℝ) :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg (sub_nonneg.mpr W.lt.le) hm) hε.le) hn
  let h := (W.hi - W.lo)/n
  have hpos : 0 < h := div_pos (sub_pos.mpr W.lt) h₀
  have hsmall : h*mass ≤ ε := by
    unfold h;rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ h₀).mpr (by linarith only [(div_lt_iff₀ hε).mp hn])
  let x (i : ℕ) := W.lo + i*h
  have xm : StrictMono x := fun i j ij => add_lt_add_right
    (mul_lt_mul_of_pos_right (by exact_mod_cast ij) hpos) _
  have x₀ : x 0 = W.lo := by simp [x]
  have xn : x n = W.hi := by simp [x,h,mul_div_cancel₀ _ h₀.ne']
  let D (i : ℕ) : Band := ⟨x i,x (i+1),W.pos.trans_le (x₀.ge.trans (xm.monotone (Nat.zero_le i))),
    xm (Nat.lt_succ_self _)⟩
  refine ⟨range n,D,fun i hi => Band.le_iff.mpr ⟨x₀.ge.trans (xm.monotone (Nat.zero_le i)),
    (xm.monotone (show i+1 ≤ n from mem_range.mp hi)).trans xn.le⟩,?_,?_⟩
  · intro i _ j _ hij
    refine Set.disjoint_left.mpr fun z hzi hzj => ?_
    rcases lt_or_gt_of_ne hij with h|h
    · exact hzi.2.not_ge ((xm.monotone (show i+1 ≤ j from h)).trans hzj.1)
    · exact hzj.2.not_ge ((xm.monotone (show j+1 ≤ i from h)).trans hzi.1)
  have hw : ∑ i ∈ range n, (D i).width = W.width := by
    simpa [Band.width,D,x₀,xn,sub_eq_add_neg,add_comm] using sum_range_sub (fun i => -(1 / x i)) n
  have hl : ∑ i ∈ range n, (D i).len = W.len := by
    simpa [Band.len_eq,D,x₀,xn] using sum_range_sub (fun i => Real.log (x i)) n
  rw [← hw,← hl,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have he : (D i).hi = (D i).lo + h := by simp [D,x,add_mul,add_assoc]
  have hk := mul_le_mul_of_nonneg_right (len_le_end (D i)) hm
  rw [he] at hk
  linarith only [hk,mul_le_mul_of_nonneg_left hsmall (D i).width_pos.le]
end
end Erdos137.Price
#print axioms Erdos137.Price.fine_bands
