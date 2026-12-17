import ScalarFrameGlobal
import UpBands
import UpPredict
import UpSequence
import TraceProfile

namespace Erdos137.Scalar.Frame
open NumberField Finset Module Erdos137.Up
open scoped Classical
noncomputable section
variable {E J : Type} [Field E] [Fintype J] {n : ℕ}
    {R : J → Coordinates n J → E} {o : Option J → ℕ} {V U : J → ℕ}

theorem level_sum {N x : ℕ} (h : x ≤ N) :
    (∑ m ∈ range N, Erdos137.Up.level m x) = x := by
  rw [← sum_subset (range_mono h) (fun m _ hm => by
    rw [Erdos137.Up.level,ite_eq_right (mt mem_range.mpr hm)])]
  exact (sum_congr rfl fun m hm => ite_eq_left (mem_range.mp hm)).trans (by simp)

theorem PivotLaw.exit_bound (g : ∀ m, PivotLaw R o V U m) (ho : Function.Injective o)
    (N : ℕ) (hv : ∀ j, V j ≤ N) (j : J) : U j ≤ N := by
  have hz : layer R V (N+1) = ⊥ := by
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact (not_lt.mpr (hv a.val) a.property).elim
  have hh := (g N).increment ho (some j)
  by_contra! h
  rw [hz,changeAt,bot_inf_eq,bot_inf_eq,sub_self] at hh
  simp [layerValue,Erdos137.Up.level,h] at hh

theorem summed_value (N : ℕ) (hv : ∀ j, V j ≤ N) (hu : ∀ j, U j ≤ N)
    (b : Option J) :
    (∑ m ∈ range N, layerValue V U m b) =
      (match b with
       | none => ∑ j, ((V j:ℝ) - U j)
       | some j => (U j:ℝ)) := by
  cases b with
  | none =>
    simp only [layerValue]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_sub_distrib,level_sum (hv j),level_sum (hu j)]
  | some j => exact level_sum (hu j)

end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Frame
open NumberField Finset Module Erdos137.Up Erdos137.Price Erdos137.Shift
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {M X Z : ℕ}
  [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {J : Type} [Fintype J] {V U : J → Actual E} {fee : J → ℝ}
  {D : ∀ i, LeafData hζ t X Z (V i) (fee i)}
  {n : ℕ} (a : Arrangement hζ V U fee D)
  (o : Option J → ℕ)

def beta {I : Type} (m : Mesh t) (N : ℕ) (o : Option J → ℕ)
    (L : I → Coordinates n J → E) (H : Gal(E/ℚ) → ↥m.s → I → ℕ)
    (b : Option J) : ℝ :=
  ∑ σ, ∑ x : ↥m.s, (∑ k ∈ range N,
    changeAt E n o (layer L (H σ x) (k+1)) b) * (m.band x).len

def budgetB (e : ℝ) (n : ℕ) (T : Profile) (f : J → Profile) : Option J → ℝ
  | none => e*(n+1)*n*T.B
  | some j => (f j).B

omit [Fintype J] in
theorem read_B (i : J) :
    (∑ σ, ∑ x : ↥a.m.s, (U i σ).eval x * (a.m.band x).len) = (packet hζ 1 t (U i)).B := by
  change _ = galLog 1 t (U i)
  exact sum_congr rfl fun σ _ => (a.m.first_eq (U i σ) (a.exit i σ)).symm

theorem beta_scaled {I : Type} (L : I → Coordinates n J → E)
    (H : Gal(E/ℚ) → ↥a.m.s → I → ℕ) (B : ℝ)
    (he : (∑ j, ((packet hζ 1 t (V j)).B - (packet hζ 1 t (U j)).B)) = B)
    (hc : ∀ σ (x : ↥a.m.s) (b : Option J),
      (∑ m ∈ range (Fintype.card (Parts X Z)), changeAt E n o (layer L (H σ x) (m+1)) b) =
      (match b with
       | none => ∑ j, ((V j σ).eval x - (U j σ).eval x)
       | some j => (U j σ).eval x))
    (b : Option J) :
    beta a.m (Fintype.card (Parts X Z)) o L H b =
      (match b with | none => B | some j => (packet hζ 1 t (U j)).B) := by
  unfold beta
  simp_rw [hc]
  cases b with
  | some i => exact read_B a i
  | none =>
    simp only [sum_mul,sub_mul]
    rw [← he]
    simp_rw [sum_comm (s:=univ) (t:=(univ : Finset J))]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [sum_sub_distrib]
    rw [read_B]
    apply congrArg (· - (packet hζ 1 t (U i)).B)
    change _ = galLog 1 t (V i)
    exact sum_congr rfl fun σ _ => (a.m.first_eq (V i σ) (a.entry i σ)).symm

variable {a o} [DecidableEq J] {R : J → Coordinates n J → E}
    (z : J → ℕ) (A : Coordinates n J → Coordinates n J → 𝓞 E)
    (hi : ∀ i j, IsIntegral ℤ ((z i:E)*R i j)) (hz : ∀ i, 0 < z i)

include hz in
theorem beta_rows (ho : Function.Injective o)
    (hv : ∀ σ (x : ↥a.m.s) i, (cutVal t σ x (V i):ℝ) = (V i σ).eval x)
    (hu : ∀ σ (x : ↥a.m.s) i, (cutVal t σ x (U i):ℝ) = (U i σ).eval x)
    (hp : ∀ σ (x : ↥a.m.s) m,
      PivotLaw R o (fun i => cutVal t σ x (V i)) (fun i => cutVal t σ x (U i)) m)
    (B : ℝ)
    (he : (∑ j, ((packet hζ 1 t (V j)).B - (packet hζ 1 t (U j)).B)) = B)
    (b : Option J) :
    beta a.m (Fintype.card (Parts X Z)) o (graphField R z A hi)
        (fun σ x => graphOrder (fun i => a.orders i σ x)) b =
      (match b with | none => B | some j => (packet hζ 1 t (U j)).B) := by
  refine beta_scaled a o _ _ B he ?_ b
  intro σ x c
  let input := fun i => cutVal t σ x (V i)
  have hin : (fun i => a.orders i σ x) = input := by
    funext i
    have h := a.orders_spec i σ x (u:=x) ⟨le_rfl,a.m.lt _ x.property⟩
    exact Nat.cast_injective (R:=ℝ) (h.trans (hv σ x i).symm)
  have hV (i) : input i ≤ Fintype.card (Parts X Z) := by
    rw [← hin]
    exact (card_filter_le ..).trans (le_of_eq card_univ)
  have hU := PivotLaw.exit_bound (hp σ x) ho _ hV
  rw [hin]
  have hc (m : ℕ) := ((hp σ x m).graph z A hi hz ho).2.2 c
  refine (sum_congr rfl (fun m _ => hc m)).trans ?_
  refine (summed_value _ hV hU c).trans ?_
  cases c <;> simp only [input,hv,hu]

end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift.Band Sink Erdos137.Price Erdos137.Shift Erdos137.Shift.Pair
open NumberField Finset Module Erdos137.Up Sink.Cyclotomic MeasureTheory
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  {w k : ℕ} (hw : 2*Z ≤ k*w) {t : ℝ} (ht : (X:ℝ) ≤ t) (hx : 1 ≤ (X:ℝ))

set_option maxHeartbeats 1600000 in
include d hw ht hx in
theorem one_log (σ : Gal(E/ℚ)) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := Erdos137.Up.entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    (∑ i, (first 1 t (V i σ).eval - first 1 t (U i σ).eval)) =
      ((n:ℝ)+1)*n*(Trace.profile X).B := by
  intro C act n V U
  have hh := Eval.sum univ (fun i _ =>
    (eval_first (V i σ) one_pos (hx.trans ht)).sub (eval_first (U i σ) one_pos (hx.trans ht)))
  have hs : Set.Ico (1:ℝ) X ⊆ Set.Ico 1 t := Set.Ico_subset_Ico le_rfl ht
  rw [← hh.val, intervalIntegral.integral_of_le (hx.trans ht), ← integral_Ico_eq_integral_Ioc]
  let f : ℝ → ℝ := fun s => ((n:ℝ)+1)*n*((Trace.carry s:ℝ)/s)
  trans ∫ s in Set.Ico (1:ℝ) t, (Set.Ico (1:ℝ) X).indicator f s
  · apply setIntegral_congr_fun measurableSet_Ico
    intro v hv
    simp only [← sub_div,← sum_div]
    by_cases h : v < X
    · rw [Set.indicator_of_mem (show v ∈ Set.Ico (1:ℝ) X from ⟨hv.1,h⟩)]
      have he := inside_orders d w k hw t ht σ hv.1 h id rfl
      simp only [id_eq,order_sum,Erdos137.Up.observe,ite_eq_left hv.2] at he
      rw [he]
      unfold f
      ring
    rw [Set.indicator_of_notMem (show v ∉ Set.Ico (1:ℝ) X from fun e => h e.2)]
    have he := outside_orders d w k hw t ht σ (zero_lt_one.trans_le hv.1) (le_of_not_gt h) id rfl
    simp only [id_eq,Erdos137.Up.observe,ite_eq_left hv.2] at he
    rw [he,zero_div]
  rw [setIntegral_indicator measurableSet_Ico,Set.inter_eq_self_of_subset_right hs,
    integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hx]
  unfold f
  rw [intervalIntegral.integral_const_mul]
  rfl

set_option maxHeartbeats 1600000 in
include d hw ht hx in
theorem total_log :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := Erdos137.Up.entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    (∑ i, ((packet hζ 1 t (V i)).B - (packet hζ 1 t (U i)).B)) =
      (finrank ℚ E:ℝ)*(n+1)*n*(Trace.profile X).B := by
  intro C act n V U
  change (∑ i, (galLog 1 t (V i) - galLog 1 t (U i))) = _
  unfold galLog
  simp_rw [← sum_sub_distrib]
  rw [sum_comm]
  have hh := one_log d hw ht hx
  have hcard : Fintype.card Gal(E/ℚ) = finrank ℚ E := by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  calc
    _ = ∑ _ : Gal(E/ℚ), ((n:ℝ)+1)*n*(Trace.profile X).B :=
      sum_congr rfl fun σ _ => hh σ
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,hcard]; ring

end
end Erdos137.Scalar.Frame
