import GeomPull
namespace Erdos137.Up
open Erdos137.Relative NumberField Real Finset
open scoped Classical ComplexConjugate
noncomputable section

theorem split_roots {u b c : ℂ} (hb : b^2-u*b+1=0) (hc : c^2-u*c+1=0)
    (y : ℂ) : splitSq u b 1 y = splitSq u c 1 y := by
  have h : (b-c)*(b+c-u)=0 := by linear_combination hb-hc
  rcases mul_eq_zero.mp h with h|h
  · rw [sub_eq_zero.mp h]
  rw [show b = u-c by linear_combination h,split_swap]

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

omit [NumberField K] [NumberField L] in
theorem split_pull (j : K →+* L) (v : InfinitePlace L) {u y : K} {b c : ℂ}
    (hb : b^2-v.embedding (j u)*b+1=0)
    (hc : c^2-(v.comap j).embedding u*c+1=0) :
    splitSq (v.embedding (j u)) b 1 (v.embedding (j y)) =
    splitSq ((v.comap j).embedding u) c 1 ((v.comap j).embedding y) := by
  have he : v.comap j = InfinitePlace.mk (v.embedding.comp j) := by
    rw [← InfinitePlace.comap_mk,InfinitePlace.mk_embedding]
  rw [he] at hc ⊢
  rcases InfinitePlace.embedding_mk_eq (v.embedding.comp j) with h|h
  · rw [h] at hc ⊢
    exact split_roots hb hc _
  rw [h] at hc ⊢
  change c^2-conj (v.embedding (j u))*c+1=0 at hc
  change _ = splitSq (conj (v.embedding (j u))) c 1 (conj (v.embedding (j y)))
  have hh : (conj b)^2-conj (v.embedding (j u))*conj b+1=0 := by
    simpa only [map_add,map_sub,map_mul,map_pow,map_one,map_zero] using congrArg conj hb
  rw [← split_roots hh hc]
  simpa only [map_one] using (split_conj (v.embedding (j u)) b 1 (v.embedding (j y))).symm

end
end Erdos137.Up
#print axioms Erdos137.Up.split_pull
