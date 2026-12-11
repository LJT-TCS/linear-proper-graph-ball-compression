import Research.Proofs.Lead.NestedCover
namespace Research.Compact.Nested
open Lead
variable {G : Graph n} {S : Cut G} {s : Sample n}
/-- Level zero is off, level k+1 is the k-neighborhood. -/
def level (S : Cut G) (w : Fin n) (k : Nat) (x : Fin n) := S.wall w ∧ 0<k ∧ Within G (k-1) w x
private theorem mono (w k l) (h : k ≤ l) : Subset (level S w k) (level S w l) := by
  rintro x ⟨hw,hk,p⟩; exact ⟨hw,by omega,within_mono p (by omega)⟩
def Union (S : Cut G) (v : Fin n → Nat) : VertexSet n := fun x => ∃ w,level S w (v w) x
/-- At an active gate use the smallest neighborhood hitting any retained positive witness. -/
def core (S : Cut G) (O U : VertexSet n) : VertexSet n := fun x => ∃ w,O w ∧ ∀ k y,U y → level S w k y → level S w k x

theorem positive {c : Fin n} {r : Int} (hb : Realizes (Ball G c r) s) (hl : S.left c) (hr : Subset s.pos S.right) :
    ∃ (O : VertexSet n) (f : Fin n → Fin n), Subset O S.wall ∧ (∀ w,O w → s.pos (f w)) ∧
      let U := fun x => ∃ w,O w ∧ f w=x
      Subset s.pos (core S O U) ∧ Subset (core S O U) (Ball G c r) := by
  classical
  let cap w := if Within G r.toNat c w then r.toNat-dist G c w+1 else 0
  have start : Covers (level S) s.pos cap := by
    intro x hx; have bx := (hb.1 x hx).2
    obtain ⟨w,i,j,hw,hi,hj,le⟩ := S.split hl (hr x hx) bx
    have reach := within_mono hi (by omega : i ≤ r.toNat)
    have := (dist_spec ⟨_,hi⟩).2 _ hi
    exact ⟨w,hw,by simp [cap,reach],within_mono hj (by simp [cap,reach]; omega)⟩
  obtain ⟨v,le,cov,priv⟩ := privatize (mono (S := S)) start
  let f w := if h : 0<v w then (priv w h).choose else c
  have spec w (h : 0<v w) : s.pos (f w) ∧ ∀ j k,level S j k (f w) → (if j=w then v j ≤ k else v j < k) := by simpa [f,h] using (priv w h).choose_spec
  have own w (h : 0<v w) : level S w (v w) (f w) := by
    obtain ⟨j,hit⟩ := cov _ (spec w h).1
    have m := (spec w h).2 j _ hit
    by_cases e : j=w; exact e ▸ hit; simp [e] at m
  refine ⟨(fun w => 0<v w),f,fun w h => (own w h).1,fun w h => (spec w h).1,?_,?_⟩
  · intro x hx; obtain ⟨j,hit⟩ := cov _ hx; refine ⟨j,hit.2.1,?_⟩
    rintro k _ ⟨w,act,rfl⟩ seen
    have m := (spec w act).2 j k seen
    exact mono j _ _ (by split at m <;> omega) x hit
  · rintro x ⟨w,act,all⟩
    have ⟨_,hk,path⟩ := all _ _ ⟨w,act,rfl⟩ (own w act)
    have e := le w; unfold cap at e; split at e
    next z => have ds := dist_spec ⟨_,z⟩; have := ds.2 _ z
              exact ⟨(hb.1 _ (spec w act).1).1,within_mono (within_join ds.1 path) (by omega)⟩
    next => omega

def Needs (S : Cut G) (s : Sample n) (w : Fin n) := ∃ k y, s.neg y ∧ level S w k y

theorem negatives (S : Cut G) (s : Sample n) (base : Fin n) : ∃ g : Fin n → Fin n,
    (∀ w,Needs S s w → s.neg (g w)) ∧ ∀ w k y,s.neg y → level S w k y → level S w k (g w) := by
  classical
  have pick w (h : Needs S s w) : ∃ z,s.neg z ∧ ∀ k y,s.neg y → level S w k y → level S w k z := by
    obtain ⟨i,⟨z,hz,hit⟩,min⟩ := nat_least h
    exact ⟨z,hz,fun k y hy h => mono w i k (min _ ⟨y,hy,h⟩) z hit⟩
  let g w := if h : Needs S s w then (pick w h).choose else base
  have ok w (h : Needs S s w) : s.neg (g w) ∧ ∀ k y,s.neg y → level S w k y → level S w k (g w) := by simpa [g,h] using (pick w h).choose_spec
  exact ⟨g,fun w h => (ok w h).1,fun w k y hy hit => (ok w ⟨k,y,hy,hit⟩).2 _ _ hy hit⟩

theorem excludes {a r} (hl : S.left a) (hr : Subset s.neg S.right) {kept : VertexSet n}
    (near : ∀ w k y,s.neg y → level S w k y → ∃ z,kept z ∧ level S w k z)
    (avoid : ∀ z,kept z → ¬ Ball G a r z) : ∀ x,s.neg x → ¬ Ball G a r x := by
  intro x hx hit
  obtain ⟨w,i,j,hw,p,v,le⟩ := S.split hl (hr x hx) hit.2
  obtain ⟨z,hz,_,_,path⟩ := near w (j+1) x hx ⟨hw,by omega,v⟩
  exact avoid z hz ⟨hit.1,within_mono (within_join p path) (by omega)⟩
end Research.Compact.Nested