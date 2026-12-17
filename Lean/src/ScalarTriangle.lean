import ScalarSwap

namespace Erdos137.Scalar
open Module LinearMap Chain
noncomputable section
variable {K V U S : Type} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- At one fixed slot and level the successive output coordinates
match the input levels after permutation and a unimodular lifting.
The signs of individual leading restrictions are immaterial. -/
def Triangular (L : Submodule K U) (us vs : List (U →ₗ[K] V))
    (ts rs : List (Submodule K V)) : Prop :=
  us.length = ts.length ∧ vs.length = rs.length ∧
  ∃ (cs : List (U →ₗ[K] V)) (P : Module.End K L), cs.length = rs.length ∧
    (cs.zip rs).Perm (us.zip ts) ∧ LinearMap.det P ^ 2 = 1 ∧
    ∀ x : L, Leads (vals vs (P x).val) (vals cs x.val)

theorem Triangular.single (L : Submodule K V) :
    Triangular L [LinearMap.id] [LinearMap.id] [L] [L] := by
  refine ⟨rfl,rfl,[LinearMap.id],LinearMap.id,rfl,.refl _,by simp,?_⟩
  exact fun _ => ⟨Or.inl rfl,fun _ => trivial⟩

namespace Chain

private theorem cutList {I : Type} (rs : List I) (m : ℕ) (hm : m < rs.length) :
    ∃ cs c ds, cs.length = m ∧ rs = cs ++ c :: ds := by
  refine ⟨rs.take m,rs[m],rs.drop (m+1),by simp [hm.le],?_⟩
  rw [← List.drop_eq_getElem_cons hm,List.take_append_drop]

private theorem middle_swap {I : Type} {a b : List I} {l : I} {c : List I}
    (h : (a ++ l::b).Perm c) (d : I) :
    (a ++ d::l::b).Perm (c ++ [d]) ∧ (a ++ l::d::b).Perm (c ++ [d]) := by
  have hh : (a ++ d::l::b).Perm (c ++ [d]) :=
    List.perm_middle.trans ((h.cons d).trans (List.perm_append_comm (l₁ := [d]) (l₂ := c)))
  exact ⟨hh,((List.Perm.swap _ _ _).append_left _).trans hh⟩

def fork (up : Bool) (f : U →ₗ[K] V) :=
  if up then [f.coprod LinearMap.id,LinearMap.snd K U V]
  else [f.coprod (-LinearMap.id), f.comp (LinearMap.fst K U V)]

@[simp] theorem vals_fork (up : Bool) (f : U →ₗ[K] V) (fs : List (U × V →ₗ[K] V))
    (x : U × V) :
    vals (fork up f ++ fs) x = couple up (f x.1) x.2 (vals fs x) := by
  cases up
  · simp [fork,couple,sub_eq_add_neg]
  · simp [fork,couple]

theorem zip_carry (us : List (U →ₗ[K] V)) (ts : List (Submodule K V)) :
    (carry us).zip ts = (us.zip ts).map (fun p => (p.1.comp (LinearMap.fst K U V),p.2)) :=
  List.zip_map_left ..

variable [FiniteDimensional K V]
  {A : Chain K V S} {s : S} {us fs gs : List (A.U →ₗ[K] V)}
  {ts xs ys : List (Submodule K V)} {ls : List (S → Submodule K V)}

set_option maxHeartbeats 700000 in
theorem triangular_step
    (hh : Triangular (A.input s) us (fs ++ A.read :: gs) ts (xs ++ A.output s :: ys))
    (hfs : Route A.input ⊤ A.P fs ls) (hx : fs.length = xs.length)
    (M : Submodule K V) (hp : A.output s ≤ M ∨ M ≤ A.output s) (up : Bool) :
    Triangular ((A.input s).prod M) (carry us ++ [LinearMap.snd K A.U V])
      (carry fs ++ (fork up A.read ++ carry gs)) (ts ++ [M])
      (xs ++ (A.output s ⊔ M) :: (A.output s ⊓ M) :: ys) := by
  obtain ⟨hu,hv,rs,P,hr,hπ,hP,h⟩ := hh
  simp only [List.length_append,List.length_cons,hx] at hv hr
  obtain ⟨cs,c,ds,hl,rfl⟩ := cutList rs xs.length (by omega)
  simp only [List.length_append,List.length_cons,hl] at hr
  rw [List.zip_append hl,List.zip_cons_cons] at hπ
  have hz := hπ.map (fun p => (p.1.comp (LinearMap.fst K A.U V),p.2))
  simp only [List.map_append,List.map_cons,← zip_carry] at hz
  have hperm := middle_swap hz (LinearMap.snd K A.U V,M)
  have hc := hx.trans hl.symm
  simp only [vals_append,vals_cons] at h
  refine ⟨by simp [carry,hu],by cases up <;> simp [fork,carry] <;> omega,?_⟩
  have hcs : (carry cs).length = xs.length := by simp [carry,hl]
  have hus : (carry us).length = ts.length := by simp [carry,hu]
  rcases hp with ha|ha
  · obtain ⟨D,hD,hd⟩ := new_high hfs hc P hP h M ha up
    rw [sup_eq_right.mpr ha,inf_eq_left.mpr ha]
    refine ⟨carry cs ++ LinearMap.snd K A.U V :: c.comp (LinearMap.fst K A.U V) :: carry ds,
      pairEnd _ _ D, by simp [carry,hl]; omega,?_,(pair_det _ _ D).symm ▸ hD,?_⟩
    · rw [List.zip_append hcs,List.zip_append hus]
      exact hperm.1
    · rintro ⟨⟨x,y⟩,hx,hy⟩
      rw [vals_append,vals_fork,vals_carry,vals_carry,vals_append,vals_cons,vals_cons,vals_carry,vals_carry]
      exact hd (⟨x,hx⟩,⟨y,hy⟩)
  · obtain ⟨D,hD,hd⟩ := old_high hfs hc P hP h M ha up
    rw [sup_eq_left.mpr ha,inf_eq_right.mpr ha]
    refine ⟨carry cs ++ c.comp (LinearMap.fst K A.U V) :: LinearMap.snd K A.U V :: carry ds,
      pairEnd _ _ D, by simp [carry,hl]; omega,?_,(pair_det _ _ D).symm ▸ hD,?_⟩
    · rw [List.zip_append hcs,List.zip_append hus]
      exact hperm.2
    · rintro ⟨⟨x,y⟩,hx,hy⟩
      rw [vals_append,vals_fork,vals_carry,vals_carry,vals_append,vals_cons,vals_cons,vals_carry,vals_carry]
      exact hd (⟨x,hx⟩,⟨y,hy⟩)

variable {as bs cs : List (S → Submodule K V)}

theorem Built.triangular (b : Built A us fs gs as bs cs) (s : S) :
    Triangular (A.input s) us (fs ++ A.read :: gs) (as.map (· s))
      (bs.map (· s) ++ A.output s :: cs.map (· s)) := by
  induction b with
  | start L =>
    rw [output_start]
    exact Triangular.single (L s)
  | @up A us fs gs ts xs ys p M hp ih =>
    have H := triangular_step ih p.device.1
      (by rw [List.length_map,p.device.1.length]) (M s) (hp s) true
    rw [List.map_append,List.map_singleton,List.map_cons,output_raise]
    exact H
  | @down A us fs gs ts xs ys p M hp ih =>
    have H := triangular_step ih p.device.1
      (by rw [List.length_map,p.device.1.length]) (M s) (hp s) false
    rw [List.map_append,List.map_singleton,List.map_append,List.map_singleton,
      List.append_assoc,List.singleton_append,output_lower]
    change Triangular ((A.input s).prod (M s))
      (carry us ++ [LinearMap.snd K A.U V])
      ((carry fs ++ [A.read.coprod (-LinearMap.id)]) ++
        A.read.comp (LinearMap.fst K A.U V) :: carry gs) _ _
    rw [List.append_assoc,List.singleton_append]
    exact H

end Chain
end
end Erdos137.Scalar
