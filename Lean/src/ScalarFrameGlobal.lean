import UpInside
import ScalarFrameDirected

namespace Erdos137.Scalar.Frame
open Module NumberField Finset Matrix Sink Setting
open scoped Classical
noncomputable section

variable {E I J : Type} [Field E] {s n k : ℕ}
abbrev Tube (E : Type) [Field E] (s n k : ℕ) :=
  (Panel n k → E) →ₗ[E] ((Fin s → E) × (Panel n k → E))

def Probe (r : (Fin s → E) ≃ₗ[E] (Fin s → E)) :
    (Fin s ⊕ J) → (Fin s ⊕ J → E) →ₗ[E] E
  | .inl j => (LinearMap.proj j).comp
      (r.toLinearMap.comp (LinearMap.pi fun i => LinearMap.proj (.inl i)))
  | .inr j => LinearMap.proj (.inr j)

theorem probe_main (r : (Fin s → E) ≃ₗ[E] (Fin s → E)) (y : Fin s ⊕ J → E) (j : Fin s) :
    Probe r (.inl j) y = r (fun i => y (.inl i)) j := rfl

theorem probe_aux (r : (Fin s → E) ≃ₗ[E] (Fin s → E)) (y : Fin s ⊕ J → E) (j : J) :
    Probe r (.inr j) y = y (.inr j) := rfl

section Assembly
variable [Fintype I] {m : I → ℕ} (A : ∀ i, Tube E s (m i) k)
    (r : (Fin s → E) ≃ₗ[E] (Fin s → E))

def injectPanel (i : I) (x : Panel (m i) k → E) : Whole m k → E :=
  fun a => if e : a.1 = i then x (e ▸ a.2) else 0

omit [Fintype I] in
theorem panel_own (i : I) (x : Panel (m i) k → E) :
    pick (A:=fun j => Panel (m j) k) i (injectPanel i x) = x := by
  funext a
  change injectPanel i x ⟨i,a⟩ = _
  simp [injectPanel]

omit [Fintype I] in
theorem panel_other (i b : I) (h : b ≠ i) (x : Panel (m i) k → E) :
    pick (A:=fun j => Panel (m j) k) b (injectPanel i x) = 0 := by
  funext a
  change injectPanel i x ⟨b,a⟩ = 0
  simp [injectPanel,h]

omit [Fintype I] in
theorem panel_live (q : Whole m k → ℕ) (h : ℕ) (i : I) (x : Panel (m i) k → E)
    (hx : x ∈ active E (fun a => q ⟨i,a⟩) h) :
    injectPanel i x ∈ active E q h := by
  rintro ⟨b,a⟩ ha
  by_cases e : b = i
  · subst b
    simpa [injectPanel] using hx a ha
  simp [injectPanel,e]

def inspectRow (x : Whole m k → E) (j : Fin s ⊕ Whole m k) := Probe r j (mergeAll A x)

theorem see_main (i : I) (x : Panel (m i) k → E) (j : Fin s) :
    inspectRow A r (injectPanel i x) (.inl j) = r (A i x).1 j := by
  rw [inspectRow,probe_main]
  have he : (∑ b, (A b (pick b (injectPanel i x))).1) = (A i x).1 := by
    rw [sum_eq_single i,panel_own]
    · intro b _ hb
      rw [panel_other _ _ hb,map_zero]
      rfl
    simp
  exact congrArg (fun y => r y j) he

theorem see_own (i : I) (x : Panel (m i) k → E) (a : Panel (m i) k) :
    inspectRow A r (injectPanel i x) (.inr ⟨i,a⟩) = (A i x).2 a := by
  change (A i (pick i (injectPanel i x))).2 a = _
  rw [panel_own]

theorem see_other (i b : I) (h : b ≠ i) (x : Panel (m i) k → E) (a : Panel (m b) k) :
    inspectRow A r (injectPanel i x) (.inr ⟨b,a⟩) = 0 := by
  change (A b (pick b (injectPanel i x))).2 a = _
  rw [panel_other _ _ h,map_zero]
  rfl

def obsMatrix : Matrix (Whole m k) (Fin s ⊕ Whole m k) E :=
  Matrix.of fun i j => Probe r j (basisRow A i)

theorem inspectRow_eq (x : Whole m k → E) : x ᵥ* obsMatrix A r = inspectRow A r x := by
  have hx : (∑ j, x j • atom (A:=fun i => Panel (m i) k) (E:=E) j.1 j.2) = x := by
    funext i
    rw [Finset.sum_apply,sum_eq_single i]
    · simp [atom]
    · intro j _ hj
      simp [atom,Pi.single_eq_of_ne hj.symm]
    simp
  funext j
  rw [inspectRow]; conv_rhs => rw [← hx,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul,Matrix.vecMul,dotProduct,obsMatrix,Matrix.of_apply,basisRow]

end Assembly

section Road
variable {m : I → ℕ} (A : ∀ i, Tube E s (m i) k)
  (r : (Fin s → E) ≃ₗ[E] (Fin s → E))
  (q : Whole m k → ℕ) (d : Fin s ⊕ Whole m k → ℕ) (L : I → ℕ) (h : ℕ)

structure Road : Prop where
  early : ∀ (i : I) (a : Fin (m i)) (b : Fin (4*k+2)), h ≤ d (.inr ⟨i,a,front b⟩) →
    ∃ x ∈ active E (fun t => q ⟨i,t⟩) h,
      First b (earlyPort (A i x).2 a) ∧ ∀ c, c ≠ a → earlyPort (A i x).2 c = 0
  late : ∀ (i : I) (a : Fin (m i)) (b : Fin (2*k+1)), h ≤ d (.inr ⟨i,a,rear b⟩) →
    ∃ x ∈ active E (fun t => q ⟨i,t⟩) h,
      First b (latePort (A i x).2 a) ∧ (∀ c, earlyPort (A i x).2 c = 0) ∧
      (∀ c, c < a → latePort (A i x).2 c = 0) ∧ (¬ a.val < L i → (A i x).1 = 0)
  primary : ∀ j, h ≤ d (.inl j) →
    ∃ i, ∃ x ∈ active E (fun t => q ⟨i,t⟩) h,
      First j (r (A i x).1) ∧ (∀ c, earlyPort (A i x).2 c = 0) ∧
      ∀ c : Fin (m i), c.val < L i → latePort (A i x).2 c = 0

variable [Fintype I]
def position (m : I → ℕ) (k : ℕ) (L : I → ℕ) :=
  numbering (priority (m:=m) (k:=k) L)
theorem pos_injective : Function.Injective (position m k L) := numbering_injective _

variable {A r q d L h}
theorem rank_le (L : I → ℕ) (a b : Fin s ⊕ Whole m k) :
    letI := reading (position m k L) (pos_injective L) s
    a ≤ b → priority L (part a) ≤ priority L (part b) := by
  intro h
  exact numbering_le _ (read_rev _ (pos_injective L) _ _ h)

theorem Road.front_lift (g : Road A r q d L h) (i : I) (a : Fin (m i)) (b : Fin (4*k+2))
    (hb : h ≤ d (.inr ⟨i,a,front b⟩)) :
    letI := reading (position m k L) (pos_injective L) s
    ∃ y ∈ active E q h, First (.inr ⟨i,a,front b⟩) (inspectRow A r y) := by
  let _ := reading (position m k L) (pos_injective L) s
  obtain ⟨x,hx,⟨ht,he⟩,hz⟩ := g.early i a b hb
  refine ⟨injectPanel i x,panel_live q h _ _ hx,?_,fun j hj => ?_⟩
  · rw [see_own]; exact ht
  have hp := rank_le L _ _ hj.le
  change priority L (part j) ≤ priority (m:=m) (k:=k) L (some ⟨i,a,front b⟩) at hp
  rw [front_priority] at hp
  rcases j with j | ⟨c,l,u⟩
  · rw [show priority L (part (.inl (β:=Whole m k) j)) = key3 2 0 0 from rfl,key3_le] at hp
    omega
  by_cases hci : c = i
  · subst c
    rw [see_own]
    change priority (m:=m) (k:=k) L (some ⟨i,l,u⟩) ≤ _ at hp
    rcases front_rear u with ⟨v,rfl⟩|⟨v,rfl⟩
    · rw [front_priority,key3_le] at hp
      by_cases hl : l = a
      · subst l
        have hv : v ≠ b := by rintro rfl; exact hj.false
        exact he v (by omega)
      exact congrFun (hz l hl) v
    rw [rear_priority,key3_le] at hp
    split at hp <;> omega
  exact see_other A r _ _ hci x _

theorem Road.rear_lift (g : Road A r q d L h) (i : I) (a : Fin (m i)) (b : Fin (2*k+1))
    (hb : h ≤ d (.inr ⟨i,a,rear b⟩)) :
    letI := reading (position m k L) (pos_injective L) s
    ∃ y ∈ active E q h, First (.inr ⟨i,a,rear b⟩) (inspectRow A r y) := by
  let _ := reading (position m k L) (pos_injective L) s
  obtain ⟨x,hx,⟨ht,he⟩,hz,hw,hp'⟩ := g.late i a b hb
  refine ⟨injectPanel i x,panel_live q h _ _ hx,?_,fun j hj => ?_⟩
  · rw [see_own]; exact ht
  have hp := rank_le L _ _ hj.le
  change priority L (part j) ≤ priority (m:=m) (k:=k) L (some ⟨i,a,rear b⟩) at hp
  rw [rear_priority] at hp
  rcases j with j | ⟨c,l,u⟩
  · rw [show priority L (part (.inl (β:=Whole m k) j)) = key3 2 0 0 from rfl,key3_le] at hp
    rw [see_main,hp' (by split at hp <;> omega),map_zero]
    rfl
  by_cases hci : c = i
  · subst c
    rw [see_own]
    change priority (m:=m) (k:=k) L (some ⟨i,l,u⟩) ≤ _ at hp
    rcases front_rear u with ⟨v,rfl⟩|⟨v,rfl⟩
    · exact congrFun (hz l) v
    rw [rear_priority,key3_le] at hp
    by_cases hl : l = a
    · subst l
      have hv : v ≠ b := by rintro rfl; exact hj.false
      exact he v (by omega)
    exact congrFun (hw l (by split_ifs at hp <;> omega)) v
  exact see_other A r _ _ hci x _

theorem Road.main_lift (g : Road A r q d L h) (a : Fin s)
    (ha : h ≤ d (.inl a)) :
    letI := reading (position m k L) (pos_injective L) s
    ∃ y ∈ active E q h, First (.inl a) (inspectRow A r y) := by
  let _ := reading (position m k L) (pos_injective L) s
  obtain ⟨i,x,hx,⟨ht,he⟩,hz,hw⟩ := g.primary a ha
  refine ⟨injectPanel i x,panel_live q h _ _ hx,?_,fun j hj => ?_⟩
  · rw [see_main]; exact ht
  have hp := rank_le L _ _ hj.le
  change priority L (part j) ≤ key3 2 0 0 at hp
  rcases j with j | ⟨c,l,u⟩
  · rw [see_main]
    exact he j (read_main _ (pos_injective L) _ _ hj)
  by_cases hci : c = i
  · subst c
    rw [see_own]
    change priority (m:=m) (k:=k) L (some ⟨i,l,u⟩) ≤ _ at hp
    rcases front_rear u with ⟨v,rfl⟩|⟨v,rfl⟩
    · exact congrFun (hz l) v
    rw [rear_priority,key3_le] at hp
    exact congrFun (hw l (by split at hp <;> omega)) v
  exact see_other A r _ _ hci x _

theorem Road.route (g : Road A r q d L h) :
    letI := reading (position m k L) (pos_injective L) s
    Routed q d h (inspectRow A r) := by
  let _ := reading (position m k L) (pos_injective L) s
  intro j hj
  rcases j with j | ⟨i,a,b⟩
  · exact g.main_lift j hj
  rcases front_rear b with ⟨b,rfl⟩|⟨b,rfl⟩
  · exact g.front_lift i a b hj
  exact g.rear_lift i a b hj

end Road
end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Frame
open Module NumberField Finset Matrix Sink Setting
open scoped Classical
noncomputable section
variable {E I J : Type} [Field E] {s k : ℕ} {m : I → ℕ}
    (r : (Fin s → E) ≃ₗ[E] (Fin s → E)) (o : Option J → ℕ) (t : ℕ)

def flagBelow (E : Type) [Field E] (s : ℕ) (o : Option J → ℕ) (t : ℕ) :=
  kernelHead (E:=E) (V:=Fin s ⊕ J → E) (fun j => LinearMap.proj j)
    (fun j => t ≤ o (part j))

theorem flag_main (x : Fin s ⊕ J → E) :
    x ∈ flagBelow E s o t ↔ (t ≤ o none → ∀ i, x (.inl i) = 0) ∧
      ∀ i, t ≤ o (some i) → x (.inr i) = 0 := by
  constructor
  · exact fun h => ⟨fun h' i => h (.inl i) h',fun i => h (.inr i)⟩
  rintro ⟨h,g⟩ (i | i) hi
  · exact h hi i
  exact g i hi

theorem probe_flag :
    kernelHead (Probe (J:=J) r) (fun j => t ≤ o (part j)) = flagBelow E s o t := by
  ext x
  rw [flag_main]
  constructor
  · intro h
    refine ⟨fun ht i => ?_,fun i => h (.inr i)⟩
    have he : r (fun j => x (.inl j)) = 0 := funext fun j => h (.inl j) ht
    exact congrFun (r.injective (he.trans (map_zero _).symm)) i
  rintro ⟨h,g⟩ (i | i) hi
  · rw [probe_main,show (fun j => x (.inl j)) = 0 from funext (h hi),map_zero]; rfl
  exact g i hi

variable [Fintype I] {A : ∀ i, Tube E s (m i) k}
  {r}
  {q : Whole m k → ℕ} {d : Fin s ⊕ Whole m k → ℕ} {L : I → ℕ} {h : ℕ}

def liveBelow (d : Fin s ⊕ J → ℕ) (o : Option J → ℕ) (h t : ℕ) :=
  {j : Live d h // o (part j.val) < t}

instance [Fintype J] (d : Fin s ⊕ J → ℕ) (h : ℕ) :
    Fintype (liveBelow d o h t) := by unfold liveBelow; infer_instance

set_option maxHeartbeats 900000 in
theorem Road.pivots (g : Road A r q d L h) (e : Live d h ≃ Live q h) :
    LinearIndependent E (fun i : Live q h => basisRow A i.val) ∧
    ∀ t : ℕ, finrank E (↥(layer (basisRow A) q h ⊓ flagBelow E s (position m k L) t)) =
      Fintype.card (liveBelow d (position m k L) h t) := by
  let o := position m k L
  let _ := reading o (pos_injective L) s
  obtain ⟨x,hx⟩ := Routed.cutting _ (inspectRow_eq A r) g.route
  have hw : ∀ i j, Probe r j (basisRow A i) = obsMatrix A r i j := fun _ _ => rfl
  refine ⟨cut_independent _ _ hw hx e,fun t => ?_⟩
  have ha : ∀ i j : Fin s ⊕ Whole m k, i ≤ j → t ≤ o (part j) → t ≤ o (part i) :=
    fun i j h h' => h'.trans (read_rev o (pos_injective L) i j h)
  have hh := cut_pivots _ _ hw hx e (fun j => t ≤ o (part j)) ha
  rw [probe_flag] at hh
  refine hh.trans ?_
  let S : Fintype {j : Live d h // ¬ t ≤ o (part j.val)} :=
    @Subtype.fintype (Live d h) (fun j => ¬ t ≤ o (part j.val))
      (fun j => @instDecidableNot (t ≤ o (part j.val)) (Classical.propDecidable _)) inferInstance
  exact @Fintype.card_congr _ _ S (inferInstance : Fintype (liveBelow d o h t))
    (Equiv.subtypeEquiv (Equiv.refl _) (fun _ => not_le))

end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift.Band Sink
open NumberField Finset Module Real Filter Topology
open scoped Classical MatrixOrder ComplexOrder
noncomputable section
variable {E I G : Type} [Field E] [NumberField E] [Fintype I] {X M Z r q w k : ℕ}
  {F : Family G E I X} {Y : ℝ} {h : I → (ZMod M)ˣ} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  {Q : ∀ i, Lines (F.J i) (orbit hm hf (h i)) Y Z} {t : ℝ}
  {u : E} {hu : u^2=3}
  (P : Layout F Q r q w k t (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))

def splitCount (i : I) := (P i).middle.xs.length * (2*(r*q)+1)

def sequence : Option (Inputs F r (2*(r*q)) k) → ℕ :=
  position (fun i => spanLines r (2*(r*q)) (Fintype.card (F.J i))) k (splitCount (hu:=hu) P)

theorem sequence_injective : Function.Injective (sequence (hu:=hu) P) :=
  pos_injective _

section Exits
variable {S C V : Type} (T D : Request S C V) (w k) (s : S ⊕ V)

theorem front_order (b : Fin (4*k+2)) :
    Lane.outputOrder T D w k s (front b) = Lane.earlyOrder T w k s b :=
  rowOrder_left _ _ (T.counts w k).2.1 (D.counts w k).2.2.2
    (by omega : 4*k+2+(2*k+1)=6*k+3) s b

theorem rear_order (b : Fin (2*k+1)) :
    Lane.outputOrder T D w k s (rear b) = Lane.lateOrder D w k s b :=
  rowOrder_right _ _ (T.counts w k).2.1 (D.counts w k).2.2.2
    (by omega : 4*k+2+(2*k+1)=6*k+3) s b

end Exits

set_option maxHeartbeats 1200000 in
omit [Fintype I] in
theorem road_of_slot (l b : ℕ) (hb : 0 < b)
    (s : ∀ i, (F.J i × Cell X) ⊕ ((ZMod M)ˣ × ℝ))
    (V U : Inputs F r (2*(r*q)) k → ℕ)
    (hv : ∀ i a j, V ⟨i,a,j⟩ = Lane.inputOrder ((reset (Q i) t).T a)
      ((reset (Q i) t).D a) w k (s i) j)
    (he : ∀ i a j, U ⟨i,a,j⟩ = Lane.outputOrder ((reset (Q i) t).T a)
      ((reset (Q i) t).D a) w k (s i) j)
    (M0 : Fin (2*(r*q)+1) → ℕ)
    (R : (Fin (2*(r*q)+1) → E) ≃ₗ[E] (Fin (2*(r*q)+1) → E))
    (hr : ∀ j, b ≤ M0 j → ∃ i v, s i = .inl v ∧
      M0 = (markPart F (r*q) i v).q ∧
      R = (change (markPart F (r*q) i v).R (markPart F (r*q) i v).det).symm) :
    Road (actions P l) R V (Sum.elim M0 U) (splitCount (hu:=hu) P) b := by
  have hh (i : I) :
      (fun a => V ⟨i,a⟩) = packetOrder (reset (Q i) t).T (reset (Q i) t).D
        (spanLines r (2*(r*q)) (Fintype.card (F.J i))) w k (s i) :=
    funext fun a => hv i a.1 a.2
  constructor
  · intro i a j hj
    rw [hh]
    change b ≤ U ⟨i,a,front j⟩ at hj
    rw [he,front_order] at hj
    exact early_all (P i).lanes ((P i).middle.act l) (s i) b a j hj
  · intro i a j hj
    rw [hh]
    change b ≤ U ⟨i,a,rear j⟩ at hj
    rw [he,rear_order] at hj
    obtain ⟨x,hx,h1,h2,h3,h4⟩ := (P i).late_all l (s i) b hb
      (fun v _ => ⟨_,⟨steps (hu:=hu) P l i v b⟩⟩) a j hj
    exact ⟨x,hx,h1,h2,h3,fun hn => h4 (Or.inl hn)⟩
  intro j hj
  obtain ⟨i,v,hs,h1,h2⟩ := hr j hj
  change b ≤ M0 j at hj
  rw [h1] at hj
  refine ⟨i,?_⟩
  rw [hh,hs,h2]
  exact (P i).main_all l b v _ (steps (hu:=hu) P l i v b) j hj

end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift.Band Sink Erdos137.Price Erdos137.Up
open NumberField Finset Module
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X M Z : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime) {hf : (X:ℝ) < M-1}
  {a : (ZMod M)ˣ} {J : Type} [Fintype J] (act : J → Gal(E/ℚ))
  {Y : ℝ} (Q : Lines J (orbit hm hf a) Y Z)
  (side : J → Bool) (hi : Function.Injective act)
  (ho : ∀ j, (orbit hm hf a).side (side j) = hζ.autToPow ℚ (act j)) (hy : (X:ℝ) ≤ Y)
  (w k l : ℕ)
  (ht : (Q.T l).tag = fun s => (side s.1,s.2))
  (hd : (Q.D l).tag = fun s => (side s.1,s.2))

private theorem read_list {α S : Type} {n : ℕ} (xs : List α) (ys : List (S → ℕ))
    (f : α → S → ℕ) (e : xs.map f = ys) (hx : xs.length = n) (hy : ys.length = n)
    (s : S) (i : Fin n) :
    f (grab xs hx i) s = rowOrder ys hy s i := by
  subst ys
  simp only [grab,rowOrder,List.get_eq_getElem,List.getElem_map,finCongr_apply,Fin.val_cast]

include hi ho hy ht hd in
theorem read_lane_orders (σ : Gal(E/ℚ)) {v : ℝ} (hv : 0 < v) (j : Fin (6*k+3)) :
    let s := slot act X (hζ.autToPow ℚ) σ v
    cutVal Y σ v (startRow hζ hm a act (Q.T l) (Q.D l) w k j) =
      Lane.inputOrder (Q.T l) (Q.D l) w k s j ∧
    cutVal Y σ v (endRow hζ hm a act (Q.T l) (Q.D l) w k j) =
      Lane.outputOrder (Q.T l) (Q.D l) w k s j := by
  intro s
  have h₁ := (Q.T l).inputs_eq w k
  have h₂ := (Q.T l).outputs_eq w k
  have h₃ := (Q.D l).sink.in_eq w k Z
  have h₄ := (Q.D l).sink.out_eq w k
  rw [Q.ht,ht,Q.source] at h₁
  rw [ht,Q.source] at h₂
  have hs : (Q.D l).sink.tag = (Q.D l).tag := rfl
  have hD : (Q.D l).sink.D = (Q.D l).D := rfl
  rw [hs,hd,hD,Q.sink] at h₃ h₄
  simp only [cutVal,startRow,endRow,Q.ht,read_tag hζ hm act side hi ho hy _ σ hv,Nat.floor_natCast]
  constructor
  · unfold startTag Lane.inputOrder
    refine read_list _ _ (decode (fun s : J × Cell X => (side s.1,s.2))
      ((orbit hm hf a).extend Y) Z) ?_ _ _ s j
    rw [incoming,List.map_append,h₁,h₃]
  unfold endTag Lane.outputOrder
  refine read_list _ _ (decode (fun s : J × Cell X => (side s.1,s.2))
    ((orbit hm hf a).extend Y) 1) ?_ _ _ s j
  rw [outgoing,List.map_append,h₂,h₄]

end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Frame
open NumberField Finset Module Erdos137.Up
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {s : ℕ}

theorem count_live (q : J → ℕ) (m : ℕ) :
    (Fintype.card (Live q (m+1)):ℝ) = ∑ i, Erdos137.Up.level m (q i) := by
  rw [level_card]
  exact_mod_cast Fintype.card_subtype _

theorem count_below (d : Fin s ⊕ J → ℕ) (o : Option J → ℕ) (m t : ℕ) :
    (Fintype.card (liveBelow d o (m+1) t):ℝ) =
      ∑ i, if o (part i) < t then Erdos137.Up.level m (d i) else 0 := by
  let f := fun i => if o (part i) < t then d i else 0
  have e : liveBelow d o (m+1) t ≃ Live f (m+1) :=
    { toFun := fun j => ⟨j.val.val,by simpa [f,j.property] using j.val.property⟩
      invFun := fun j => by
        have he : o (part j.val) < t := by
          by_contra h
          have := j.property
          simp [f,h] at this
        exact ⟨⟨j.val,by simpa [f,he] using j.property⟩,he⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,count_live]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : o (part j) < t <;> simp [f,h,Erdos137.Up.level]

theorem count_pair (p q : J → ℕ) (a : Fin s → ℕ) (m : ℕ)
    (he : (∑ i, (Erdos137.Up.level m (p i) - Erdos137.Up.level m (q i))) = ∑ j, Erdos137.Up.level m (a j)) :
    Nonempty (Live (Sum.elim a q) (m+1) ≃ Live p (m+1)) := by
  apply Fintype.card_eq.mp
  have hh : (Fintype.card (Live (Sum.elim a q) (m+1)):ℝ) = Fintype.card (Live p (m+1)) := by
    simp only [count_live,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    rw [← he,sum_sub_distrib]
    exact sub_add_cancel .. 
  exact_mod_cast hh

end
end Erdos137.Scalar.Frame
namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift.Band Sink
open NumberField Finset Module Erdos137.Up
open scoped Classical
noncomputable section
variable {E I G : Type} [Field E] [NumberField E] [Fintype I] {X M Z r q w k : ℕ}
  {F : Family G E I X} {Y : ℝ} {h : I → (ZMod M)ˣ} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  {Q : ∀ i, Lines (F.J i) (orbit hm hf (h i)) Y Z} {t : ℝ}
  {u : E} {hu : u^2=3}
  (P : Layout F Q r q w k t (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))

def PivotLaw {J : Type} [Fintype J] {n : ℕ} (R : J → Coordinates n J → E)
    (o : Option J → ℕ) (V U : J → ℕ) (m : ℕ) : Prop :=
  LinearIndependent E (fun i : Live V (m+1) => R i.val) ∧
  ∀ T : ℕ, (finrank E (↥(layer R V (m+1) ⊓ flagBelow E (n+1) o T)):ℝ) =
    (if o none < T then ∑ j, (Erdos137.Up.level m (V j) - Erdos137.Up.level m (U j)) else 0) +
      ∑ j, if o (some j) < T then Erdos137.Up.level m (U j) else 0

set_option maxHeartbeats 1400000 in
theorem pivot_of_slot (l m : ℕ)
    (s : ∀ i, (F.J i × Cell X) ⊕ ((ZMod M)ˣ × ℝ))
    (V U : Inputs F r (2*(r*q)) k → ℕ)
    (hv : ∀ i a j, V ⟨i,a,j⟩ = Lane.inputOrder ((reset (Q i) t).T a)
      ((reset (Q i) t).D a) w k (s i) j)
    (he : ∀ i a j, U ⟨i,a,j⟩ = Lane.outputOrder ((reset (Q i) t).T a)
      ((reset (Q i) t).D a) w k (s i) j)
    (M0 : Fin (2*(r*q)+1) → ℕ)
    (R : (Fin (2*(r*q)+1) → E) ≃ₗ[E] (Fin (2*(r*q)+1) → E))
    (hr : ∀ j, m+1 ≤ M0 j → ∃ i v, s i = .inl v ∧
      M0 = (markPart F (r*q) i v).q ∧
      R = (change (markPart F (r*q) i v).R (markPart F (r*q) i v).det).symm)
    (hc : (∑ i, (Erdos137.Up.level m (V i) - Erdos137.Up.level m (U i))) = ∑ j, Erdos137.Up.level m (M0 j)) :
    PivotLaw (rows P l) (sequence (hu:=hu) P) V U m := by
  let o := sequence (hu:=hu) P
  have g := road_of_slot (hu:=hu) P l (m+1) (Nat.succ_pos _) s V U hv he M0 R hr
  obtain ⟨e⟩ := count_pair V U M0 m hc
  obtain ⟨hind,ht⟩ := g.pivots e
  refine ⟨hind,fun T => ?_⟩
  refine (congrArg Nat.cast (ht T)).trans ((count_below (Sum.elim M0 U) o m T).trans ?_)
  rw [Fintype.sum_sum_type,hc]
  refine congrArg (· + ∑ j, if o (some j) < T then Erdos137.Up.level m (U j) else 0) ?_
  by_cases h0 : sequence (hu:=hu) P none < T <;> simp [part,o,h0]

end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift.Band Sink Erdos137.Price
open NumberField Finset Module Erdos137.Up Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  {w k : ℕ} (hw : 2*Z ≤ k*w) {t : ℝ} (ht : (X:ℝ) ≤ t) {u : E} {hu : u^2=3}
  (P : Layout (family hζ hm hf hF Y A hd) Q r q w k t
    (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))

set_option maxHeartbeats 2400000 in
include d hw ht in
theorem actual_pivots (l : ℕ) (σ : Gal(E/ℚ)) {v : ℝ} (hv : 1 ≤ v) (m : ℕ) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := Erdos137.Up.entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    PivotLaw (rows P l) (sequence (hu:=hu) P) (fun i => cutVal t σ v (V i))
      (fun i => cutVal t σ v (U i)) m := by
  intro C act n V U
  let S := fun i => slot (act i) X (hζ.autToPow ℚ) σ v
  have hpos := zero_lt_one.trans_le hv
  have hr (i : Clusters hζ) (a : Fin (spanLines r n (Fintype.card (C.J i))))
      (j : Fin (6*k+3)) := read_lane_orders hζ hm (act i) (reset (Q i) t) (C.slice i).side
    (injective_action hζ hF i) (orient_action hζ hm hf hF Y A hd i) ht w k a
    (d.tags i t a).1 (d.tags i t a).2 σ hpos j
  have h0 := pivot_of_slot (hu:=hu) P l m S (fun i => cutVal t σ v (V i))
    (fun i => cutVal t σ v (U i)) (fun i a j => (hr i a j).1) (fun i a j => (hr i a j).2)
  rcases lt_or_ge v (X:ℝ) with hx | hx
  · let i := owner hζ σ
    let j : Fiber hζ hF i := ⟨(baseEquiv hF).symm σ,by rw [Equiv.apply_symm_apply]⟩
    have hj : action hζ hF i j = σ := (baseEquiv hF).apply_symm_apply σ
    let s := (j,currentCell hv hx)
    let a := markPart C (r*q) i s
    refine h0 a.q (change a.R a.det).symm (fun _ _ => ⟨i,s,?_,rfl,rfl⟩) ?_
    · exact slot_here _ (injective_action hζ hF i) _ (s:=s) hpos ⟨hj,inside_current hv hx⟩
    rw [roster_level d w k hw t ht σ hpos m,sum_eq_single i]
    · have hh := cluster_core d t i s hpos (inside_current hv hx) m
      change clusterLevel _ _ _ _ _ _ _ _ _ _ _ (action hζ hF i j) v m i = _ at hh
      rw [hj] at hh
      exact hh
    · intro b _ hb
      refine cluster_empty _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
      rintro ⟨z,hz,_⟩
      exact hb (z.1.property.symm.trans (congrArg (owner hζ) hz))
    simp
  refine h0 (fun _ => 0) (LinearEquiv.refl E _) (by simp) ?_
  rw [roster_level d w k hw t ht σ hpos m]
  simp only [Erdos137.Up.level,Nat.not_lt_zero,ite_false,sum_const_zero]
  refine sum_eq_zero fun i _ => cluster_empty _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
  rintro ⟨s,hs⟩
  exact (not_lt.mpr hx) (hs.bounds _ hpos).2

end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Frame
open NumberField Finset Module Erdos137.Up
open scoped Classical
noncomputable section
variable {E J : Type} [Field E] [Fintype J] {n m : ℕ}
    {R : J → Coordinates n J → E} {o : Option J → ℕ} {V U : J → ℕ}

def changeAt (E : Type) [Field E] (n : ℕ) (o : Option J → ℕ)
    (W : Submodule E (Coordinates n J → E)) (b : Option J) : ℝ :=
  (finrank E (↥(W ⊓ flagBelow E (n+1) o (o b + 1))):ℝ) -
    (finrank E (↥(W ⊓ flagBelow E (n+1) o (o b))):ℝ)

def layerValue (V U : J → ℕ) (m : ℕ) : Option J → ℝ
  | none => ∑ i, (Erdos137.Up.level m (V i) - Erdos137.Up.level m (U i))
  | some j => Erdos137.Up.level m (U j)

omit [Fintype J] in
private theorem jump_eq (x : ℝ) (ho : Function.Injective o) (a b : Option J) :
    (if o a < o b + 1 then x else 0) - (if o a < o b then x else 0) =
      if a = b then x else 0 := by
  by_cases h : a = b
  · simp [h]
  have hh : o a ≠ o b := fun e => h (ho e)
  rw [ite_eq_right h]
  split_ifs <;> first | exact sub_self _ | omega

theorem PivotLaw.increment (g : PivotLaw R o V U m) (ho : Function.Injective o)
    (b : Option J) :
    changeAt E n o (layer R V (m+1)) b = layerValue V U m b := by
  rw [changeAt,g.2,g.2,add_sub_add_comm,← sum_sub_distrib,jump_eq _ ho]
  simp_rw [fun j => jump_eq (Erdos137.Up.level m (U j)) ho (some j) b]
  cases b <;> simp [layerValue]

variable [NumberField E] [DecidableEq J]
  (z : J → ℕ) (A : Coordinates n J → Coordinates n J → 𝓞 E)
  (hi : ∀ i j, IsIntegral ℤ ((z i:E)*R i j)) (hz : ∀ i, 0 < z i)

include hz in
theorem PivotLaw.graph (g : PivotLaw R o V U m) (ho : Function.Injective o) :
    let L := graphField R z A hi
    let D := graphOrder (N:=Coordinates n J) V
    Submodule.span E (Set.range L) = ⊤ ∧
    LinearIndependent E (fun i : Live D (m+1) => L i.val) ∧
    ∀ b : Option J, changeAt E n o (layer L D (m+1)) b = layerValue V U m b := by
  intro L D
  refine ⟨graph_span R z A hi,graph_independent R z A hi V _ hz (Nat.succ_pos m) g.1,?_⟩
  unfold L D
  rw [graph_layer R z A hi V _ hz (Nat.succ_pos m)]
  exact g.increment ho
end
end Erdos137.Scalar.Frame
