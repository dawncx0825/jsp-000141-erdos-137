import ScalarJoin
import ScalarAll

/- The symmetric quotient for the entire family of components. Class
indices may be reused on distinct components with different matrices.
No interaction is imposed between their marked flags. -/
namespace Erdos137.Scalar.Component
open Module Submodule Setting
noncomputable section
variable {K S J M : Type} [Field K] [DecidableEq J] [Fintype J]
  [Fintype M] [Nonempty M] (B : M → Setting K S J) (r w : ℕ)

def together := combined (fun m => (B m).complete r w)

theorem total_degree :
    finrank K (together B r w).U =
      Fintype.card M * ((1+r*(2*Fintype.card J))*(2*(r*w)+1)) := by
  rw [together,dimension]
  simp [Setting.complete_degree]

variable (f : S → M) (off : ∀ s m, m ≠ f s → (B m).t s = 0)

include off in
omit [Nonempty M] [Fintype M] in
theorem inactive (s : S) (l : ℕ) (hl : 0 < l) (m : M) (hm : m ≠ f s) :
    ((B m).complete r w).output (s,l) = ⊥ := by
  rw [Setting.complete_output]
  apply row_bot
  intro i
  have ht := off s m hm
  have ha : (B m).a s = 0 := Nat.eq_zero_of_le_zero (by simpa [ht] using (B m).cap s)
  simpa [clipped,ht,ha] using hl

include off in
theorem target (s : S) (l : ℕ) :
    (together B r w).output (s,l) = (B (f s)).levels (r*w) (r*w) (r*w) (s,l) := by
  cases l with
  | zero =>
    have hh (m : M) : ((B m).complete r w).output (s,0) = ⊤ := by
      rw [Setting.complete_output]
      exact row_top _ ((B m).det _) _ _ (fun _ => Nat.zero_le _)
    rw [← Setting.complete_output,hh]
    exact top _ (s,0) hh
  | succ l =>
    rw [← Setting.complete_output]
    exact (single (fun m => (B m).complete r w) _ (f s)
      (inactive B r w f off s _ (Nat.succ_pos l))).1

include off in
theorem kernel_zero (s : S) (l : ℕ) (hl : 0 < l) :
    Submodule.pi Set.univ (fun m => ((B m).complete r w).output (s,l)) ⊓
      LinearMap.ker (total (K := K) (V := Space K (r*w)) (M := M)) = ⊥ :=
  (single (fun m => (B m).complete r w) _ (f s) (inactive B r w f off s _ hl)).2

include off in
theorem target_rows (s : S) (A : Matrix (Fin 2) (Fin 2) K) (ha : A.det ≠ 0)
    (u : K) (hu : ∀ j, A 0 j = u*(B (f s)).A ((B (f s)).tag s) 0 j) :
    let N := r*w
    let Y := B (f s)
    Adapted (fun m => (together B r w).output (s,m))
      (clipped N (Y.t s) (Y.a s) N N) (rho (2*N) A) ∧
    ∀ i : Fin (2*N+1), (clipped N (Y.t s) (Y.a s) N N i : ℝ) =
      order (2*N) (Y.t s) (Y.a s) i.val := by
  simp_rw [target B r w f off]
  exact (B (f s)).leading _ _ _ ha u hu

end
end Erdos137.Scalar.Component
