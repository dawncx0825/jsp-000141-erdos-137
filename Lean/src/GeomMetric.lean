import GeomUniform

namespace Erdos137.Relative
open Erdos364 Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open NumberField Real Finset
open scoped ComplexConjugate Matrix
noncomputable section

/-- Squared norm after applying the adjugate of the splitting matrix. -/
def splitSq (u b x y : ℂ) : ℝ := ‖y-(u-b)*x‖^2 + ‖b*x-y‖^2

theorem split_det {u b : ℂ} (hu : u^2=3) (hb : b^2-u*b+1=0) :
    ‖(!![b-u,b;1,-1] : Matrix (Fin 2) (Fin 2) ℂ).det‖ = 1 := by
  rw [Matrix.det_fin_two]
  norm_num
  apply Directions.unit_norm (n:=4) (by decide)
  rw [show (4:ℕ)=2*2 by rfl,pow_mul]
  have h : (u-b-b)^2 = -1 := by linear_combination 4*hb + hu
  rw [h]
  norm_num

theorem split_swap (u b x y : ℂ) : splitSq u (u-b) x y = splitSq u b x y := by
  unfold splitSq
  rw [sub_sub_cancel,norm_sub_rev y (b*x),norm_sub_rev ((u-b)*x) y,add_comm]

theorem split_conj (u b x y : ℂ) :
    splitSq (conj u) (conj b) (conj x) (conj y) = splitSq u b x y := by
  unfold splitSq
  simp only [← map_sub,← map_mul,Complex.norm_conj]

private theorem split_coord {u b w : ℂ} (h : (2*b-u)^2 = -1) (hw : w+1 ≠ 0) :
    log (splitSq u b 1 (Orbit.coord u b w))/2 = splitLog 1 w := by
  have hn : ‖2*b-u‖ = 1 := Directions.unit_norm (n:=4) (by decide)
    (by rw [show (4:ℕ)=2*2 by rfl,pow_mul,h]; norm_num)
  have h₁ : Orbit.coord u b w - (u-b) = (2*b-u)*w/(w+1) := by
    unfold Orbit.coord
    field_simp
    ring
  have h₂ : b - Orbit.coord u b w = (2*b-u)/(w+1) := by
    unfold Orbit.coord
    field_simp
    ring
  have he : splitSq u b 1 (Orbit.coord u b w) = ‖(1:ℂ)/(w+1)‖^2*(1+‖w‖^2) := by
    rw [splitSq,mul_one,mul_one,h₁,h₂,norm_div,norm_div,norm_div,norm_mul,hn,norm_one]
    ring
  rw [he,log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr (div_ne_zero one_ne_zero hw))) (by positivity),log_pow,splitLog]
  push_cast
  ring

variable {K : Type} [Field K] [NumberField K] {r q ζ I z : K} {n : ℕ}

def embeddingRoot (ζ : K) (v : InfinitePlace (point r q)) : ℂ :=
  letI := baseEmbedding v
  extendBase r ζ

def metricLog (ζ : K) (v : InfinitePlace (point r q)) (x y : point r q) :=
  log (splitSq (v.embedding (rootAt r q)) (embeddingRoot ζ v) (v.embedding x) (v.embedding y))/2

theorem embeddingRoot_eq (hζ : ζ^2-r*ζ+1=0) (v : InfinitePlace (point r q)) :
    (embeddingRoot ζ v)^2-v.embedding (rootAt r q)*embeddingRoot ζ v+1 = 0 := by
  let _ := baseEmbedding v
  let g := extendBase r
  rw [baseEmbedding_root v g]
  change (g ζ)^2-g r*g ζ+1=0
  simpa only [map_pow,map_sub,map_add,map_mul,map_one,map_zero] using congrArg g hζ

theorem metric_flag (hr : r^2=3) (hζ : ζ^2-r*ζ+1=0)
    (v : InfinitePlace (point r q)) (j : Fin 12) :
    metricLog ζ v (embed (rootAt_sq q hr) (basis j).x) (embed (rootAt_sq q hr) (basis j).y) =
      flagLog (rootAt r q) j v := by
  have ht := (dualFlag_cost (rootAt_sq q hr) v (embeddingRoot_eq hζ v) j).2
  simpa only [metricLog,splitSq,dualFlag,ArchRoot.sqLen,Matrix.cons_val_zero,Matrix.cons_val_one,
    Complex.norm_conj] using ht

theorem mark_form (τ : Gal((point r q)/(base r))) :
    form (rootAt r q) (mark τ) = τ.symm (form (rootAt r q) (generator r q)) := by
  have hu : τ.symm (rootAt r q) = rootAt r q := by
    unfold rootAt
    rw [AlgEquiv.commutes]
  rw [form,form,map_add,map_sub,map_pow,map_mul,map_one,hu]
  rfl

theorem metric_mark (hn : 1 < n) (hr : r^2=3) (hζ : ζ^2-r*ζ+1=0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) (hI : I=2*ζ-r) :
    let q := Orbit.coord r ζ z
    ∀ (τ : Gal((point r q)/(base r))) (v : InfinitePlace (point r q)),
      metricLog ζ v 1 (mark τ) = rowLog n (rootAt r q) (mark τ) 1 v := by
  intro q τ v
  let _ := baseEmbedding v
  let g := extendBase r
  let σ : Fibre r q := (⟨v.embedding,fun _ => rfl⟩ : Fibre r q).comp τ.symm.toAlgHom
  obtain ⟨hw,hcoord⟩ := fibreRoot_spec hn hi he hI g σ
  have hi' : (g I)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  have hdet : (2*g ζ-g r)^2 = -1 := by
    rw [hI,map_sub,map_mul,map_ofNat] at hi'
    exact hi'
  have hs := row_split hn hr hζ hi he hI g σ one_ne_zero
  change log ‖σ 1‖ + log ‖σ (form (rootAt r q) (generator r q))‖/2 + Score.splitHeight n =
    splitLog (σ 1) (fibreRoot g ζ σ) at hs
  have hu : v.embedding (mark τ) = Orbit.coord (g r) (g ζ) (fibreRoot g ζ σ) := hcoord
  rw [metricLog,map_one,hu,baseEmbedding_root v g]
  change log (splitSq (g r) (g ζ) 1 (Orbit.coord (g r) (g ζ) (fibreRoot g ζ σ)))/2 = _
  rw [split_coord hdet (Orbit.denom (Orbit.off_target hi' (by omega) hw))]
  rw [map_one] at hs
  rw [← hs,rowLog,mark_form,← InfinitePlace.norm_embedding_eq,← InfinitePlace.norm_embedding_eq]
  rw [map_one]
  rfl

end
end Erdos137.Relative
#print axioms Erdos137.Relative.metric_mark
#print axioms Erdos137.Relative.metric_flag
