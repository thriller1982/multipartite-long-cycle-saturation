import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q11_19 : qGoal base v11 e19 :=
  qIndexed_sound base (p:=[v11, v10, v15, v13, v16, v14, v9, v0, v1, v2, v7, v4, v6, v8, v3, v12, v17])
    (q:=[e13, e21, e15, e18, e16, e20, e24, e0, e1, e10, e6, e3, e5, e11, e25, e23]) (by decide)

theorem q11_20 : qGoal base v11 e20 :=
  qIndexed_sound base (p:=[v11, v10, v15, v13, v16, v14, v17, v12, v3, v2, v1, v6, v4, v7, v5, v0, v9])
    (q:=[e13, e21, e15, e18, e16, e19, e23, e25, e2, e1, e9, e3, e6, e4, e8, e24]) (by decide)

theorem q11_21 : qGoal base v11 e21 :=
  qIndexed_sound base (p:=[v11, v10, v9, v14, v16, v13, v4, v6, v8, v5, v0, v1, v2, v3, v12, v17, v15])
    (q:=[e13, e12, e20, e16, e18, e26, e3, e5, e7, e8, e0, e1, e2, e25, e23, e17]) (by decide)

theorem q11_22 : qGoal base v11 e22 :=
  qIndexed_sound base (p:=[v11, v10, v9, v14, v17, v12, v3, v2, v1, v0, v5, v8, v6, v4, v13, v16])
    (q:=[e13, e12, e20, e19, e23, e25, e2, e1, e0, e8, e7, e5, e3, e26, e18]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
