import ScalarCombined
import ScalarMoments

/- Choose the tail threshold first, the number of sink steps only
after fixing the cluster bound c, and the degree n last. -/
namespace Erdos137.Scalar.Sink
open Filter Topology
noncomputable section

theorem mesh_bound (B c δ : ℝ) (hB : 0 ≤ B) (hc : 0 ≤ c) (hd : 0 ≤ δ)
    (n Z k w : ℕ) (hk : 0 < k) (hn : k ≤ n) (hZ : (Z:ℝ) ≤ B*n)
    (hw : (w:ℝ) ≤ 2*Z/k+1) :
    2*(Z:ℝ)*c+6*k*(c*w^2)+5*(Z:ℝ)^2*δ ≤
      (c*(2*B+6*(2*B+1)^2)/k+5*B^2*δ)*n^2 := by
  have hkr : (0:ℝ) < k := by positivity
  have hnk : (k:ℝ) ≤ n := by exact_mod_cast hn
  have hw' : (w:ℝ)*k ≤ (2*B+1)*n := by
    have hi := mul_le_mul_of_nonneg_right hw hkr.le
    rw [add_mul,div_mul_cancel₀ _ hkr.ne'] at hi
    linarith
  have ha : 2*(Z:ℝ)*c*k ≤ 2*(B*n)*c*n := by gcongr
  have hb := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hw' 2) (by positivity : 0 ≤ 6*c)
  have hq : 5*(Z:ℝ)^2*δ*k ≤ 5*(B*n)^2*δ*k := by gcongr
  apply le_of_mul_le_mul_right _ hkr
  rw [add_mul,add_mul,show ((c*(2*B+6*(2*B+1)^2)/k+5*B^2*δ)*(n:ℝ)^2)*k =
    (c*(2*B+6*(2*B+1)^2)+5*B^2*δ*k)*(n:ℝ)^2 by field_simp]
  linarith only [ha,hb,hq]

theorem parameter_order (B ε : ℝ) (hB : 0 ≤ B) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ c : ℝ, 0 ≤ c → ∃ k : ℕ, 0 < k ∧
      ∀ (δ : ℝ), 0 ≤ δ → δ ≤ d → ∀ n Z w : ℕ, k ≤ n → (Z:ℝ) ≤ B*n →
        (w:ℝ) ≤ 2*Z/k+1 →
        2*(Z:ℝ)*c+6*k*(c*w^2)+5*(Z:ℝ)^2*δ ≤ ε*n^2 := by
  refine ⟨ε/(10*(B^2+1)),by positivity,?_⟩
  intro c hc
  obtain ⟨k,hk⟩ := exists_nat_gt (2*c*(2*B+6*(2*B+1)^2)/ε)
  have hk' : (0:ℝ) < k := (by positivity : 0 ≤ 2*c*(2*B+6*(2*B+1)^2)/ε).trans_lt hk
  have hn : 0 < k := by exact_mod_cast hk'
  rw [div_lt_iff₀ he] at hk
  refine ⟨k,hn,?_⟩
  intro δ hd hd' n Z w hN hZ hw
  refine (mesh_bound B c δ hB hc hd _ _ _ _ hn hN hZ hw).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [le_div_iff₀ (by positivity : 0 < 10*(B^2+1))] at hd'
  have hi : c*(2*B+6*(2*B+1)^2)/k ≤ ε/2 := (div_le_iff₀ hk').mpr (by linarith)
  linarith only [hi,hd',hd]

/-- A natural parameter M can increase first. No uniform bound on
the core coefficients as M varies is needed. -/
theorem ordered_limit (B ε : ℝ) (hB : 0 ≤ B) (he : 0 < ε)
    (δ c : ℕ → ℝ) (hd : ∀ M, 0 ≤ δ M) (hc : ∀ M, 0 ≤ c M)
    (ht : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ M in atTop, ∃ k : ℕ, 0 < k ∧ ∀ n Z w : ℕ, k ≤ n → (Z:ℝ) ≤ B*n →
      (w:ℝ) ≤ 2*Z/k+1 →
      2*(Z:ℝ)*c M+6*k*(c M*w^2)+5*(Z:ℝ)^2*δ M ≤ ε*n^2 := by
  obtain ⟨d,hp,h⟩ := parameter_order B ε hB he
  filter_upwards [ht.eventually (gt_mem_nhds hp)] with M hM
  obtain ⟨k,hk,hl⟩ := h (c M) (hc M)
  exact ⟨k,hk,hl _ (hd M) hM.le⟩

theorem normalize (ε A q v : ℝ) (n : ℕ) (he : 0 ≤ ε) (ha : 0 ≤ A)
    (hq : 0 ≤ q) (hl : q ≤ A*n) (hv : v ≤ ε*n^2) :
    q*v ≤ 6*A*ε*index n := by
  have h := mul_le_mul_of_nonneg_left hv hq
  have h' := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ ε*n^2)
  unfold index
  have hp : 0 ≤ A*ε*n*(3*n+2 : ℝ) := by positivity
  linarith only [h,h',hp]
end
end Erdos137.Scalar.Sink
