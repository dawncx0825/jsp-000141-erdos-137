import ScalarPrefixFlag
import ScalarSlow

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Finset Matrix NumberField Real
open scoped Classical
noncomputable section

variable {E T : Type} [Field E] [NumberField E] [Fintype T]
  (n : ℕ) (J : Type) [Fintype J] [DecidableEq J]
  (v : T → InfinitePlace E) (W : T → ℝ) (P : T → Matrix (Fin 2) (Fin 2) ℂ)
  (A : InfinitePlace E → Matrix (Fin 2) (Fin 2) ℂ)
  (ha : ∀ h, ‖(A h).det‖ = 1) (hp : ∀ i, ‖(P i).det‖ = 1)
  (L : T → ℝ)
  (hl : ∀ i, ‖(P i*A (v i)) 0 0‖^2 + ‖(P i*A (v i)) 0 1‖^2 = exp (2*L i))

include ha hp hl in
omit [NumberField E] in
theorem flags_eval :
    (flags n J v W P).Good (blockForm n J A) ∧
    (flags n J v W P).eval (blockForm n J A) = index n*∑ i, W i * L i := by
  have hm (i : T) (j : Fin (n+1)) (b : Bool) :=
    marked_prefix J (depth_le j b) _ _ (ha (v i)) (hp i) _ (hl i)
  refine ⟨bundle_good _ _ _ _ _ (fun x => (hm x.1 x.2.1 x.2.2).1),?_⟩
  rw [flags,bundle_eval,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  have h := flag_weighted n (W i) (L i)
  rw [← Fin.sum_univ_eq_sum_range,mul_assoc (index n)] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [blockForm,ite_true,Bool.false_eq_true,ite_false]
  rw [(hm i j true).2,(hm i j false).2,← step j (L i)]
  ring

def actualMetric := metric n J (flags n J v W P)

include ha hp hl in
theorem actual_fits (e C : ℝ) (hs : (∑ i, W i * L i) = e*C) :
    (actualMetric n J v W P).Fits (blockForm n J A) n e C := by
  obtain ⟨hg,hv⟩ := flags_eval n J v W P A ha hp L hl
  apply metric_fits n J A ha _ e C hg (flags_degree ..)
  rw [hv,hs]
  ring

end
end Erdos137.Scalar.Frame
