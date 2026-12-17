import ScalarFrameMain
import UpInfWeight
import OAI.NumberTheory.Transcendence.Arith.Place.Product

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift.Band Sink
open Erdos364 Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith NumberField Finset Module Real Filter Topology
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E]

theorem archLog_inf (x : E) :
    archLog x = ∑ v : InfinitePlace E, (Place.inf v).weight * log (v x) := by
  rw [archLog,sum_div]
  refine sum_congr rfl fun v _ => ?_
  rw [InfinitePlace.norm_embedding_eq]
  exact (div_mul_eq_mul_div _ _ _).symm

theorem archLog_comap (x : E) (σ : Gal(E/ℚ)) :
    archLog (σ x) = archLog x := by
  rw [archLog_inf,archLog_inf]
  conv_rhs => rw [← Erdos137.Up.inf_comap σ.toAlgHom.toRingHom]
  rfl

theorem archLog_finite (x : E) (hx : x ≠ 0) (σ : Gal(E/ℚ)) (S : Finset (FinPlace E))
    (hs : ∀ v : FinPlace E, v ∉ S → v.abv (σ x) = 1) :
    archLog x = ∑ v ∈ S, v.place.weight * (-log (v.abv (σ x))) := by
  have hp := Place.product_formula (σ x)
  have hf : Function.HasFiniteSupport
      (fun v : Place E => v.weight * log (v.abv (σ x))) := by
    refine (Place.hasFiniteMulSupport ((map_ne_zero σ).mpr hx)).subset ?_
    intro v h' he
    change v.abv (σ x) = 1 at he
    exact h' (show v.weight * log (v.abv (σ x)) = 0 by rw [he,log_one,mul_zero])
  rw [Place.finsum_split hf,finsum_eq_sum_of_support_subset (s:=S) _ (by
      intro v h'
      exact of_not_not fun hn => h' (show v.place.weight * log (v.abv (σ x)) = 0 by
        rw [hs v hn,log_one,mul_zero]))] at hp
  rw [← archLog_comap x σ,archLog_inf]
  simp only [mul_neg,sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_left hp

variable {I G : Type} [Fintype I] {X M Z r q w k : ℕ}
  {F : Family G E I X} {Y : ℝ} {h : I → (ZMod M)ˣ} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  {Q : ∀ i, Lines (F.J i) (orbit hm hf (h i)) Y Z} {t : ℝ}
  {u : E} {hu : u^2=3}
  (P : Layout F Q r q w k t (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))
  (l : ℕ) (σ : ∀ i, F.J i → Gal(E/ℚ)) (S : Finset (FinPlace E))

def localDet (v : FinPlace E) :=
  ∑ i, ∑ s : F.J i × Cell X, bandMass ((F.slice i).slot s) *
    (-log (v.abv (σ i s.1 (multiplier (hu:=hu) P l i s))))

theorem multiplier_support :
    ∃ T : Finset (FinPlace E), ∀ S : Finset (FinPlace E), T ⊆ S →
      ∀ i (s : F.J i × Cell X) (v : FinPlace E), v ∉ S →
        v.abv (σ i s.1 (multiplier (hu:=hu) P l i s)) = 1 := by
  have he : ∀ᶠ v : FinPlace E in cofinite, ∀ i (s : F.J i × Cell X),
      v.abv (σ i s.1 (multiplier (hu:=hu) P l i s)) = 1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun s => ?_
    exact Place.eventually_iff_fin.mp (Place.eventually_one
      ((map_ne_zero (σ i s.1)).mpr (multiplier_ne (hu:=hu) P l i s)))
  let ht := eventually_cofinite.mp he
  refine ⟨ht.toFinset,fun S hS i s v hv => ?_⟩
  have hv' : v ∉ ht.toFinset := fun h => hv (hS h)
  rw [Set.Finite.mem_toFinset] at hv'
  exact (of_not_not hv') i s

theorem total_finite
    (hs : ∀ i (s : F.J i × Cell X) (v : FinPlace E), v ∉ S →
      v.abv (σ i s.1 (multiplier (hu:=hu) P l i s)) = 1) :
    total (hu:=hu) P l = ∑ v ∈ S, v.place.weight * localDet (hu:=hu) P l σ v := by
  rw [total_det (hu:=hu)]
  simp only [localDet,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [archLog_finite _ (multiplier_ne (hu:=hu) P l i s) (σ i s.1) S (hs i s),mul_sum]
  exact sum_congr rfl fun v _ => by ring

theorem graphDet_finite
    (hs : ∀ i (s : F.J i × Cell X) (v : FinPlace E), v ∉ S →
      v.abv (σ i s.1 (multiplier (hu:=hu) P l i s)) = 1)
    (a : ℕ) (j : FinitePlace E → Fin 12)
    (p : Inputs F r (2*(r*q)) k → Profile) (z : Inputs F r (2*(r*q)) k → ℕ)
    (V : InfinitePlace E → Matrix (Coordinates (2*(r*q)) (Inputs F r (2*(r*q)) k))
      (Coordinates (2*(r*q)) (Inputs F r (2*(r*q)) k)) ℂ) :
    graphDet (total (hu:=hu) P l) p ((graph hu a j (2*(r*q)) _).scale V z 1) =
      (∑ v ∈ S, v.place.weight * localDet (hu:=hu) P l σ v) - ∑ i, (p i).R*log (z i:ℝ) := by
  rw [total_finite (hu:=hu) P l σ S hs]
  rfl

theorem archLog_nat (z : ℕ) : archLog (z:E) = log (z:ℝ) := by
  rw [archLog_inf]
  simp_rw [InfinitePlace.map_natCast,← sum_mul,Place.sum_weight_inf,one_mul]

theorem scale_finite {J : Type} [Fintype J] (p : J → Profile) (z : J → ℕ)
    (hz : ∀ i, 0 < z i) (ht : ∀ i (v : FinPlace E), v ∉ S → v.abv (z i) = 1) :
    ∑ i, (p i).R*log (z i:ℝ) =
      ∑ v ∈ S, v.place.weight * ∑ i, (p i).R * (-log (v.abv (z i))) := by
  have he (i : J) : log (z i:ℝ) = ∑ v ∈ S, v.place.weight * (-log (v.abv (z i))) := by
    rw [← archLog_nat (E:=E)]
    apply archLog_finite _ _ (1 : Gal(E/ℚ)) S (ht i)
    exact Nat.cast_ne_zero.mpr (hz i).ne'
  simp_rw [he,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def scaledDet (p : Inputs F r (2*(r*q)) k → Profile)
    (z : Inputs F r (2*(r*q)) k → ℕ) (v : FinPlace E) :=
  localDet (hu:=hu) P l σ v - ∑ i, (p i).R * (-log (v.abv (z i)))

theorem graphDet_scaled
    (hs : ∀ i (s : F.J i × Cell X) (v : FinPlace E), v ∉ S →
      v.abv (σ i s.1 (multiplier (hu:=hu) P l i s)) = 1)
    (a : ℕ) (j : FinitePlace E → Fin 12)
    (p : Inputs F r (2*(r*q)) k → Profile) (z : Inputs F r (2*(r*q)) k → ℕ)
    (hz : ∀ i, 0 < z i) (ht : ∀ i (v : FinPlace E), v ∉ S → v.abv (z i) = 1)
    (V : InfinitePlace E → Matrix (Coordinates (2*(r*q)) (Inputs F r (2*(r*q)) k))
      (Coordinates (2*(r*q)) (Inputs F r (2*(r*q)) k)) ℂ) :
    graphDet (total (hu:=hu) P l) p ((graph hu a j (2*(r*q)) _).scale V z 1) =
      ∑ v ∈ S, v.place.weight * scaledDet (hu:=hu) P l σ p z v := by
  rw [graphDet_finite (hu:=hu) P l σ S hs,scale_finite S p z hz ht,← sum_sub_distrib]
  exact sum_congr rfl fun v _ => (mul_sub _ _ _).symm

theorem graphDet_metric {J D : Type} [Fintype D] [DecidableEq D]
    (hs : ∀ i (s : F.J i × Cell X) (v : FinPlace E), v ∉ S →
      v.abv (σ i s.1 (multiplier (hu:=hu) P l i s)) = 1)
    (p : Inputs F r (2*(r*q)) k → Profile) (z : Inputs F r (2*(r*q)) k → ℕ)
    (hz : ∀ i, 0 < z i) (ht : ∀ i (v : FinPlace E), v ∉ S → v.abv (z i) = 1)
    (g : GraphMetric E D J) (V : InfinitePlace E → Matrix D D ℂ) (k' : ℕ) :
    graphDet (total (hu:=hu) P l) p (g.scale V z k') =
      ∑ v ∈ S, v.place.weight * scaledDet (hu:=hu) P l σ p z v := by
  change total (hu:=hu) P l - (∑ i, (p i).R*log (z i:ℝ)) = _
  rw [total_finite (hu:=hu) P l σ S hs,scale_finite S p z hz ht,← sum_sub_distrib]
  exact sum_congr rfl fun v _ => (mul_sub _ _ _).symm

end
end Erdos137.Scalar.Frame
