import UpEarlier

namespace Erdos137.Up
open NumberField Erdos137.Relative Erdos137.Scalar Erdos137.Scalar.Frame
open Erdos364 Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith Matrix Finset
open scoped Classical
noncomputable section

variable {J E : Type} [Fintype J] [DecidableEq J] [Field E] [NumberField E]
  {u : E} (hu : u^2=3) (a : ℕ) (j : FinitePlace E → Fin 12) (n : ℕ)
  (o : Option J → ℕ)

def prev (b : Option J) := {i : J // o (some i) < o b}
instance (b : Option J) : Fintype (prev o b) := by unfold prev; infer_instance

def prevMap (b : Option J) : Fin (Fintype.card (prev o b)) ↪ J :=
  (Fintype.equivFin (prev o b)).symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem prev_omit (z : J) (i : Fin (Fintype.card (prev o (some z)))) :
    prevMap o (some z) i ≠ z := by
  have hh : o (some (prevMap o (some z) i)) < o (some z) :=
    ((Fintype.equivFin (prev o (some z))).symm i).property
  intro h
  rw [h] at hh
  exact hh.false

def scheduled : GraphMetric E (Coordinates n J) J where
  main := quotientTerms (pick (prevMap o none) (Fin (n+1))) (graph hu a j n J).main
  scalar z := quotientTerms (earlier (prevMap o (some z)) n (decide (o none < o (some z)))).2
    ((graph hu a j n J).scalar z)
  flags := quotientTerms (pick (prevMap o none) (Fin (n+1))) (graph hu a j n J).flags

set_option maxHeartbeats 1600000 in
theorem scheduled_fits : (scheduled hu a j n o).Fits (blockForm n J (split u)) n (degree E)
    (chargeSum E a) := by
  obtain ⟨hm,hd,he,hs,hf,hz,hc⟩ := graph_fits hu a j n J
  let Q := blockForm n J (split u)
  let B := pick (prevMap o none) (Fin (n+1))
  have hB (v : InfinitePlace E) : (B*(Q v)⁻¹*Bᴴ).det ≠ 0 := by
    rw [show B * (Q v)⁻¹ * Bᴴ = 1 from pick_eq _ _ (main_ne n _ (split_one hu v)),det_one]
    exact one_ne_zero
  have hdis {k : ℕ} (v : InfinitePlace E) (R : Matrix (Fin k) (Fin (n+1)) ℂ) :
      embedMain J R * (Q v)⁻¹ * Bᴴ = 0 :=
    pick_disjoint _ _ (main_ne n _ (split_one hu v)) R
  have hm' := after_orthogonal B _ Q hm hB (fun i => hdis _ (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ))
  have hf' := after_orthogonal B _ Q hf hB (by
    intro i
    simp only [graph,actualMetric,Frame.metric,Frame.flags,Frame.bundle,Frame.mark]
    exact hdis _ _)
  refine ⟨hm'.1,(after_degree _ _).trans hd,hm'.2.trans he,?_,hf'.1,
    (after_degree _ _).trans hz,hf'.2.trans hc⟩
  intro z
  obtain ⟨h₁,h₂,h₃⟩ := hs z
  let b := decide (o none < o (some z))
  let e := prevMap o (some z)
  let W := (earlier e n b).2
  have hW (v : InfinitePlace E) : (W*(Q v)⁻¹*Wᴴ).det ≠ 0 :=
    earlier_good e b _ (main_ne n _ (split_one hu v))
  have hW' (v : InfinitePlace E) :
      unitRow J (Fin (n+1)) z * (Q v)⁻¹ * Wᴴ = 0 :=
    earlier_free e b _ (main_ne n _ (split_one hu v)) z (prev_omit o z)
  have hp := after_orthogonal W _ Q h₁ hW (fun i => hW' _)
  exact ⟨hp.1,(after_degree _ _).trans h₂,hp.2.trans h₃⟩

end
end Erdos137.Up
#print axioms Erdos137.Up.scheduled_fits
