import GeomPerturb
import GeomApprox

/-! Archimedean recombination of the independent corrections at
the different infinite places. Only the correction at the current
place needs to approximate the original tensor. -/
namespace Erdos137.Relative.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Gauss Cone Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section

variable {A K X : Type} [Field A] [Field K] [NumberField K] [Fintype X]
   (i : K →+* A)

theorem arch_combine (T : X → A) (U : InfinitePlace K → X → A)
    (b : K) (z : InfinitePlace K → K) (M : InfinitePlace K → ℝ) {R F : ℝ}
    (hR : ∀ w, F-R ≤ M w)
    (ha : ∀ (w : InfinitePlace K) (σ : A →+* ℂ), σ.comp i = w.embedding →
      ∑ x, ‖σ ((T - i b • U w) x)‖ ≤ exp (M w))
    (hu : ∀ (j : InfinitePlace K) (σ : A →+* ℂ), ∑ x, ‖σ (U j x)‖ ≤ exp F)
    (hz : ∀ (j w : InfinitePlace K),
      ‖w.embedding (z j) - (if w = j then w.embedding b else 0)‖ ≤ exp (-R)) :
    Arch i (T - ∑ j, correction i z U j)
      (fun σ => M (InfinitePlace.mk σ) + log (1 + Fintype.card (InfinitePlace K) : ℝ)) := by
  intro τ
  let w := InfinitePlace.mk (τ.comp i)
  obtain ⟨σ,hσ,hn⟩ : ∃ σ : A →+* ℂ, σ.comp i = w.embedding ∧ ∀ y, ‖τ y‖ = ‖σ y‖ := by
    rcases InfinitePlace.embedding_mk_eq (τ.comp i) with h|h
    · exact ⟨τ,h.symm,fun _ => rfl⟩
    · exact ⟨ComplexEmbedding.conjugate τ,h.symm,fun y => by simp⟩
  simp_rw [hn]
  let c (j : InfinitePlace K) := z j - if w = j then b else 0
  have he : T - ∑ j, correction i z U j =
      T - i b • U w - ∑ j, correction i c U j := by
    have hh (j : InfinitePlace K) : correction i c U j =
        correction i z U j - if w = j then i b • U j else 0 := by
      by_cases h : w = j <;> simp [correction,c,sub_smul,h]
    simp_rw [hh]
    rw [sum_sub_distrib]
    simp
  have hterm (j : InfinitePlace K) : ∑ x, ‖σ (correction i c U j x)‖ ≤ exp (M w) := by
    have hσ' (k : K) : σ (i k) = w.embedding k := DFunLike.congr_fun hσ k
    have h : ‖w.embedding (c j)‖ ≤ exp (-R) := by
      simpa [c,apply_ite] using hz j w
    simp only [correction,Pi.smul_apply,smul_eq_mul,map_mul,hσ',norm_mul,← mul_sum]
    refine (mul_le_mul h (hu j σ) (by positivity) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp,add_comm,← sub_eq_add_neg]
    exact hR w
  rw [he,exp_add,exp_log (by positivity : (0:ℝ) < 1+Fintype.card (InfinitePlace K))]
  simp only [Pi.sub_apply,map_sub,Finset.sum_apply,map_sum]
  refine (sum_le_sum (fun x _ => norm_sub_le _ _)).trans ?_
  rw [sum_add_distrib]
  refine le_trans (b:=exp (M w)+Fintype.card (InfinitePlace K) * exp (M w))
    (add_le_add (by simpa only [Pi.sub_apply,map_sub] using ha w σ hσ) ((sum_le_sum (fun x _ => norm_sum_le _ _)).trans ?_)) (le_of_eq ?_)
  · rw [sum_comm]
    exact (sum_le_sum (fun j _ => hterm j)).trans_eq (by simp)
  · unfold w
    ring

end
end Erdos137.Relative.Newton
#print axioms Erdos137.Relative.Newton.arch_combine
