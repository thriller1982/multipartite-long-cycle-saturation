import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q3_19 : qGoal base v3 e19 :=
  qIndexed_sound base (p:=[v3, v2, v1, v0, v5, v8, v6, v4, v13, v15, v10, v9, v14, v16, v11, v12, v17])
    (q:=[e2, e1, e0, e8, e7, e5, e3, e26, e15, e21, e12, e20, e16, e22, e14, e23]) (by decide)

theorem q3_20 : qGoal base v3 e20 :=
  qIndexed_sound base (p:=[v3, v12, v11, v10, v15, v17, v14, v16, v13, v4, v6, v8, v5, v7, v2, v1, v0, v9])
    (q:=[e25, e14, e13, e21, e17, e19, e16, e18, e26, e3, e5, e7, e4, e10, e1, e0, e24]) (by decide)

theorem q3_21 : qGoal base v3 e21 :=
  qIndexed_sound base (p:=[v3, v2, v1, v0, v5, v8, v6, v4, v13, v15, v17, v12, v11, v16, v14, v9, v10])
    (q:=[e2, e1, e0, e8, e7, e5, e3, e26, e15, e17, e23, e14, e22, e16, e20, e12]) (by decide)

theorem q3_22 : qGoal base v3 e22 :=
  qIndexed_sound base (p:=[v3, v2, v1, v0, v5, v8, v6, v4, v13, v16, v14, v9, v10, v15, v17, v12, v11])
    (q:=[e2, e1, e0, e8, e7, e5, e3, e26, e18, e16, e20, e12, e21, e17, e23, e14]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
