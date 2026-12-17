import UpPrime
import ScalarCoreBudget
import ScalarScale

namespace Erdos137.Up
open NumberField Module Filter Topology Erdos137.Scalar Erdos137.Scalar.Sink
noncomputable section

structure Choice (K : Type) [Field K] [NumberField K] (X : ℕ) (ε : ℝ) where
  r : ℕ
  M : ℕ
  pos : 0 < r
  mesh : Core.mesh r ≤ ε
  prime : M.Prime
  odd : M%2=1
  unramified : good K M
  far : (X:ℝ) < M-1
  gap : 2*(X:ℝ) ≤ M-1
  tail : tailScale r (finrank ℚ K) X 32 M ≤ ε/3

theorem choose_aux (K : Type) [Field K] [NumberField K] (X : ℕ) {ε : ℝ} (he : 0 < ε) :
    Nonempty (Choice K X ε) := by
  obtain ⟨r,hr,hm⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (Core.mesh_limit.eventually (gt_mem_nhds he))).exists
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((tailScale_limit r (finrank ℚ K) X 32).eventually (gt_mem_nhds
      (show 0 < ε/3 by positivity)))
  obtain ⟨M,hp,hM,ho,hg⟩ := prime_above K (max N (2*X+1))
  have hb : 2*(X:ℝ)+1 < M := by exact_mod_cast (show 2*X+1 < M by omega)
  exact ⟨⟨r,M,hr,le_of_lt hm,hp,ho,hg,by linarith,by linarith,le_of_lt (hN M (by omega))⟩⟩

theorem cap_at {r q : ℕ} (hr : 0 < r) (hq : 0 < q) :
    ∃ z Z : ℕ, 0 < z ∧ Z+1 = 2^z ∧ 32*(r*q) ≤ Z ∧
      (Z:ℝ) ≤ 32*((2*(r*q):ℕ):ℝ) := by
  obtain ⟨z,Z,hz,he,hl,hu⟩ := dyadic_cap (32*(r*q)) (by positivity)
  exact ⟨z,Z,hz,he,hl,by exact_mod_cast (show Z ≤ 32*(2*(r*q)) by omega)⟩

end
end Erdos137.Up
#print axioms Erdos137.Up.choose_aux
#print axioms Erdos137.Up.cap_at
