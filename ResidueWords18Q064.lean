import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q9_13 : qGoal base v9 e13 :=
  qIndexed_sound base (p:=[v9, v10, v15, v13, v4, v6, v8, v5, v0, v1, v2, v3, v12, v17, v14, v16, v11])
    (q:=[e12, e21, e15, e26, e3, e5, e7, e8, e0, e1, e2, e25, e23, e19, e16, e22]) (by decide)

theorem q9_14 : qGoal base v9 e14 :=
  qIndexed_sound base (p:=[v9, v10, v15, v13, v4, v6, v8, v5, v0, v1, v2, v3, v12, v17, v14, v16, v11])
    (q:=[e12, e21, e15, e26, e3, e5, e7, e8, e0, e1, e2, e25, e23, e19, e16, e22]) (by decide)

theorem q9_15 : qGoal base v9 e15 :=
  qIndexed_sound base (p:=[v9, v10, v15, v17, v14, v16, v11, v12, v3, v2, v1, v0, v5, v8, v6, v4, v13])
    (q:=[e12, e21, e17, e19, e16, e22, e14, e25, e2, e1, e0, e8, e7, e5, e3, e26]) (by decide)

theorem q9_16 : qGoal base v9 e16 :=
  qIndexed_sound base (p:=[v9, v14, v17, v15, v10, v11, v12, v3, v2, v1, v0, v5, v8, v6, v4, v13, v16])
    (q:=[e20, e19, e17, e21, e13, e14, e25, e2, e1, e0, e8, e7, e5, e3, e26, e18]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
