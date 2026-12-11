import Research.Proofs.Lead.CompactFibers
namespace Research.Compact
private def single (x : Fin n) : Sample n := ⟨(x = ·),fun _ => False,fun _ h => h.2⟩
theorem width_zero {G : Graph n} (base : Fin n) (hw : TreewidthAtMost G 0) : Nonempty (ProperCompression n G 1 0) := by
  obtain ⟨_,⟨d⟩⟩ := hw
  have ed (u v) (edge : G.adj u v) : False := by
    obtain ⟨i,hu,hv⟩ := d.edge_covered _ _ edge
    have ne : u ≠ v := fun e => G.loopless v (e ▸ edge)
    have incl : [u,v] ⊆ elems (d.bags i) := by simp [hu,hv]
    have h := cover (by simp [ne]) incl
    change 2 ≤ setCard (d.bags i) at h
    have := d.width_bound i; omega
  apply of_fibers base (fun x => (single x,[])) (fun x => Ball G x 0) (fun x => ⟨x,0,fun _ => Iff.rfl⟩)
  rintro s ⟨B,⟨c,r,e⟩,pos,_⟩ ⟨x,hx⟩
  have uniq y (hy : s.pos y) : c=y := (within_edgeless G ed _ _ _).mp ((e y).mp (pos y hy)).2
  have cx := uniq x hx; subst x
  refine ⟨c,⟨c,Or.inl rfl⟩,⟨fun _ eq => eq ▸ hx,fun _ h => h.elim⟩,?_,Nat.le_refl _,?_⟩
  · exact card_cover _ [c] (fun x h => by simpa [single,eq_comm] using h)
  · intro j eq
    have eq' : single j = single c := congrArg Prod.fst eq
    have hj : (single c).pos j := eq' ▸ (rfl : (single j).pos j)
    change c=j at hj; subst j
    exact ⟨fun y hy => (radius_zero G c y).mpr (uniq y hy),fun y hn hb => s.disjoint y ⟨((radius_zero G c y).mp hb) ▸ hx,hn⟩⟩
end Research.Compact