import UpLineBox

namespace Erdos137.Up
open NumberField Real Filter Finset OAI.NumberTheory.Transcendence.Arith
open Gauge OAI.NumberTheory.Beal
open NeutralSubstitution (Row Box finitePart logBand)
open scoped Classical Topology
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I]
  (u : I → Row K) (F : FinPlace K → Box K) (S : Finset (FinPlace K))

def premium (v : FinPlace K) := v.place.weight * ((F v).w 0 - (F v).w 1)
def surcharge (x : Row K) :=
  ∑ v ∈ S with lineTest ((F v).b 0) x = 0, premium F v

theorem charged (x : Row K) :
    weighted S (fun v => lineCost (F v) x) =
      weighted S (fun v => (F v).w 1) + surcharge F S x := by
  rw [weighted,weighted,surcharge,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  unfold lineCost premium
  split <;> ring

theorem volume_add :
    weighted S (fun v => (F v).vol) =
      weighted S (fun v => (F v).w 0) + weighted S (fun v => (F v).w 1) := by
  simp only [weighted,Box.vol,Fin.sum_univ_two,mul_add,sum_add_distrib]

variable (A : Set (FinPlace K)) (L : Band → Row K → Prop)

structure Boxes (D : Band) (s d δ U : ℝ) : Prop where
  std : ∀ v ∉ S, F v = Box.std
  good : ∀ v, GoodAt (F v) v
  directions : ∀ v ∈ S, ∃ i, (F v).b 0 = u i
  exactAway : ∀ v ∉ A, (F v).Exact v
  mass : 2*((d+δ)*s) ≤ weighted S (fun v => (F v).vol)
  high : -d*s + weighted S (fun v => (F v).w 0) ≤ U*s
  balance : ∀ x, x ≠ 0 → weighted S (fun v => (F v).w 1) + surcharge F S x ≤ (d-δ)*s
  mem : ∀ x, x ≠ 0 → (∀ v, (F v).Contains v x) →
    (∀ v : InfinitePlace K, ∀ i, v (x i) ≤ exp (-(d*s))) → L D x

def Boxes.data {D : Band} {s d δ U : ℝ} (h : Boxes u F S A L D s d δ U) :
    PoleData (fun i => lineTest (u i)) A L D s d δ U where
  S := S
  F := F
  standard := S.finite_toSet.eventually_cofinite_notMem.mono fun v hv => h.std v hv
  unit := fun v => (h.good v).determinant
  exactAway := h.exactAway
  vol := fun v => (F v).vol
  volume := by
    intro v
    change (if v ∈ S then (F v).vol else 0) ≤ _
    split
    · exact le_rfl
    · rename_i hv
      rw [h.std v hv]
      simp [Box.std,Box.vol]
  enough := h.mass
  mem := h.mem
  coarse := fun _ hx hc => ⟨_, h.high, sup_coarse h.good h.std hx hc⟩
  sharp := by
    intro x hx hc
    exact ⟨_, (charged F S x).trans_le (h.balance x hx), lines_cover h.good h.std u h.directions hx hc⟩

theorem bases_from_boxes (hA : A.Finite) {g : ℝ} (hg : 0 < g)
    (restrict : ∀ {D D' : Band} {x}, D' ≤ D → L D x → L D' x)
    {d δ U : ℝ} (hd : 0 < δ)
    (h : ∀ᶠ t in atTop, ∃ F S, Boxes u F S A L (logBand (add_pos hg hg) t) (exp t) d δ U) :
    ∃ N : ℕ, ∀ᶠ t in atTop, ∃ i : Fin N, spansAt L (logBand hg (t+i.val*g+g)) := by
  apply short_rows (fun i => lineTest (u i)) A L hA hg restrict (d:=d) (U:=U) hd
  filter_upwards [h] with t ht
  obtain ⟨F,S,hb⟩ := ht
  exact ⟨Boxes.data u F S A L hb⟩

end
end Erdos137.Up
#print axioms Erdos137.Up.bases_from_boxes
#print axioms Erdos137.Up.charged
