import UpPoleBasis

namespace Erdos137.Up
open NumberField Real Filter Finset OAI.NumberTheory.Transcendence.Arith
open Gauge OAI.NumberTheory.Beal
open NeutralSubstitution (Row Box finitePart)
open scoped Classical Topology
noncomputable section
variable {K : Type} [Field K] [NumberField K] {x : Row K}
  {v : FinPlace K} {B : Box K}

def lineTest (u : Row K) : Row K →ₗ[K] K :=
  u 0 • LinearMap.proj 1 - u 1 • LinearMap.proj 0

theorem lineTest_apply (u x : Row K) :
    lineTest u x = u 0 * x 1 - u 1 * x 0 := rfl

structure GoodAt (B : Box K) (v : FinPlace K) : Prop where
  determinant : B.UnitDet v
  bound : ∀ i j, v.abv (B.b i j) ≤ 1
  sorted : B.w 1 ≤ B.w 0

theorem GoodAt.sup_bound (h : GoodAt B v) (hc : B.Contains v x) :
    Gauge.sup v.place x ≤ exp (B.w 0) := by
  refine sup_le (exp_pos _).le fun i => ?_
  obtain ⟨a,ha,rfl⟩ := hc
  have hb (j : Fin 2) : v.abv (a j * B.b j i) ≤ exp (B.w 0) := by
    rw [map_mul]
    refine (mul_le_of_le_one_right (v.abv.nonneg _) (h.bound j i)).trans
      ((ha j).trans (exp_le_exp.mpr ?_))
    fin_cases j
    · exact le_rfl
    · exact h.sorted
  rw [Fin.sum_univ_two,Pi.add_apply]
  exact (v.isNonarchimedean _ _).trans (max_le (hb 0) (hb 1))

theorem GoodAt.test_bound (h : GoodAt B v) (hc : B.Contains v x) :
    v.abv (lineTest (B.b 0) x) ≤ exp (B.w 1) := by
  obtain ⟨a,ha,rfl⟩ := hc
  have hd : lineTest (B.b 0) (∑ i, a i • B.b i) = a 1 * B.det := by
    simp [lineTest_apply,Fin.sum_univ_two,Box.det]
    <;> ring
  rw [hd,map_mul,show v.abv B.det = 1 from h.determinant,mul_one]
  exact ha 1

def lineCost (B : Box K) (x : Row K) :=
  if lineTest (B.b 0) x = 0 then B.w 0 else B.w 1

variable {I : Type} {F : FinPlace K → Box K} {S : Finset (FinPlace K)}
  (h : ∀ v, GoodAt (F v) v) (hs : ∀ v ∉ S, F v = Box.std)

include h hs in
theorem sup_coarse (hx : x ≠ 0) (hc : ∀ v, (F v).Contains v x) (v : FinPlace K) :
    log (Gauge.sup v.place x) ≤ finitePart S (fun v => (F v).w 0) v.place := by
  apply (log_le_iff_le_exp (good_sup.pos _ hx)).mpr
  have hb := (h v).sup_bound (hc v)
  change _ ≤ exp (if v ∈ S then (F v).w 0 else 0)
  split
  · exact hb
  · rename_i hv
    rw [hs v hv] at hb
    exact hb

include h hs in
theorem lines_cover (u : I → Row K) (hu : ∀ v ∈ S, ∃ i, (F v).b 0 = u i)
    (hx : x ≠ 0) (hc : ∀ v, (F v).Contains v x) :
    coversRow (fun i => lineTest (u i)) S x (fun v => lineCost (F v) x) := by
  intro v
  have hb := sup_coarse h hs hx hc v
  change _ ≤ (if v ∈ S then (F v).w 0 else 0) at hb
  change _ ≤ (if v ∈ S then lineCost (F v) x else 0) ∨ ∃ i, _ ∧
    _ ≤ (if v ∈ S then lineCost (F v) x else 0)
  by_cases hv : v ∈ S
  · obtain ⟨i,hi⟩ := hu v hv
    simp only [hv,ite_true,lineCost] at hb ⊢
    by_cases he : lineTest ((F v).b 0) x = 0
    · exact Or.inl (by simpa only [he,ite_true] using hb)
    · right
      refine ⟨i,?_,?_⟩
      · rwa [← hi]
      · rw [← hi,ite_eq_right he]
        exact (log_le_iff_le_exp (v.abv.pos he)).mpr ((h v).test_bound (hc v))
  · left
    simpa only [hv,ite_false] using hb

end
end Erdos137.Up
#print axioms Erdos137.Up.lines_cover
#print axioms Erdos137.Up.sup_coarse
