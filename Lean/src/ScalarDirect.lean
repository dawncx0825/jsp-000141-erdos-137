import ScalarBuilt
import ScalarRouteMap

namespace Erdos137.Scalar
open LinearMap Module Submodule
noncomputable section
variable {K V S : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

namespace Chain
variable {A : Chain K V S} {us fs gs : List (A.U →ₗ[K] V)}
  {ts xs ys : List (S → Submodule K V)}

omit [FiniteDimensional K V] in
private theorem direct_step
    (h : us.length = ts.length ∧ ∀ s x, x ∈ A.input s ↔ ∀ p ∈ us.zip ts, p.1 x ∈ p.2 s)
    (M : S → Submodule K V) :
    (carry us ++ [LinearMap.snd K A.U V]).length = (ts ++ [M]).length ∧
      ∀ s (x : A.U × V), x ∈ (A.input s).prod (M s) ↔
        ∀ p ∈ (carry us ++ [LinearMap.snd K A.U V]).zip (ts ++ [M]), p.1 x ∈ p.2 s := by
  refine ⟨by simp [carry,h.1],?_⟩
  intro s
  rintro ⟨x,y⟩
  rw [List.zip_append (show (carry us).length = ts.length by simp [carry,h.1])]
  simp only [carry,List.zip_map_left,List.forall_mem_append,List.forall_mem_map]
  simp [h.2]

theorem Built.direct (b : Built A us fs gs ts xs ys) :
    us.length = ts.length ∧ ∀ s x, x ∈ A.input s ↔ ∀ p ∈ us.zip ts, p.1 x ∈ p.2 s := by
  induction b with
  | start L =>
    change 1 = 1 ∧ ∀ s (x : V), x ∈ L s ↔
      ∀ p ∈ [LinearMap.id (R:=K) (M:=V)].zip [L], p.1 x ∈ p.2 s
    simp
  | @up A us fs gs ts xs ys p M hp ih =>
    exact direct_step ih M
  | @down A us fs gs ts xs ys p M hp ih =>
    exact direct_step ih M

end Chain

theorem zip_iff {I J : Type} (a : List I) (b : List J) (h : a.length = b.length)
    (P : I → J → Prop) :
    (∀ p ∈ a.zip b, P p.1 p.2) ↔ ∀ i : Fin a.length, P (a.get i) (b.get (Fin.cast h i)) := by
  constructor
  · intro hp i
    have he : i.val < (a.zip b).length := by simp [List.length_zip,← h]
    simpa only [List.getElem_zip,List.get_eq_getElem,Fin.val_cast] using
      hp _ (List.getElem_mem he)
  · intro hp p hmem
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hmem
    have ha : i < a.length := by simpa [List.length_zip,← h] using hi
    rw [List.getElem_zip]
    exact hp ⟨i,ha⟩

namespace Route
variable {U : Type} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  {L : S → Submodule K U} {fs gs : List (U →ₗ[K] V)} {ts ds : List (S → Submodule K V)}

def table (h : Route L ⊤ ⊥ fs ts) : U ≃ₗ[K] (Fin ts.length → V) :=
  h.equiv.trans (LinearEquiv.funCongrLeft K V (finCongr h.length).symm)

theorem table_at (h : Route L ⊤ ⊥ fs ts) (x : U) (i : Fin ts.length) :
    h.table x i = fs.get (Fin.cast h.length.symm i) x := rfl

theorem sum_table (h : Route L ⊤ ⊥ fs ts) (e : Energy V) (x : U) :
    ∑ i, e.e (h.table x i) = Chain.work e fs x := by
  rw [work_eq]
  exact Equiv.sum_comp (finCongr h.length).symm (fun i => e.e (coords fs x i))

theorem table_direct (h : Route L ⊤ ⊥ fs ts)
    (d : ∀ s x, x ∈ L s ↔ ∀ p ∈ fs.zip ts, p.1 x ∈ p.2 s) (s : S) (x : U) :
    x ∈ L s ↔ ∀ i, h.table x i ∈ ts.get i s := by
  rw [d,zip_iff fs ts h.length (fun f T => f x ∈ T s)]
  constructor
  · intro hp i
    exact hp (Fin.cast h.length.symm i)
  · intro hp i
    exact hp (Fin.cast h.length i)

end Route
end
end Erdos137.Scalar
