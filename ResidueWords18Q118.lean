import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q17_13 : qGoal base v17 e13 :=
  qIndexed_sound base (p:=[v17, v15, v13, v4, v6, v8, v5, v0, v1, v2, v3, v12, v11, v16, v14, v9, v10])
    (q:=[e17, e15, e26, e3, e5, e7, e8, e0, e1, e2, e25, e14, e22, e16, e20, e12]) (by decide)

theorem q17_14 : qGoal base v17 e14 :=
  qIndexed_sound base (p:=[v17, v12, v3, v2, v1, v0, v5, v8, v6, v4, v13, v15, v10, v9, v14, v16, v11])
    (q:=[e23, e25, e2, e1, e0, e8, e7, e5, e3, e26, e15, e21, e12, e20, e16, e22]) (by decide)

theorem q17_15 : qGoal base v17 e15 :=
  qIndexed_sound base (p:=[v17, v15, v10, v9, v14, v16, v11, v12, v3, v2, v1, v0, v5, v8, v6, v4, v13])
    (q:=[e17, e21, e12, e20, e16, e22, e14, e25, e2, e1, e0, e8, e7, e5, e3, e26]) (by decide)

theorem q17_16 : qGoal base v17 e16 :=
  qIndexed_sound base (p:=[v17, v14, v9, v10, v15, v13, v4, v6, v8, v5, v0, v1, v2, v3, v12, v11, v16])
    (q:=[e19, e20, e12, e21, e15, e26, e3, e5, e7, e8, e0, e1, e2, e25, e14, e22]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
