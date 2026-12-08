import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q10_28 : qGoal base v10 e28 :=
  qIndexed_sound base (p:=[v10, v3, v2, v1, v0, v5, v8, v6, v4, v11, v15, v19, v16, v17, v21, v25, v9, v13, v12, v14, v18, v22, v26, v24, v27, v23, v20])
    (q:=[e40, e2, e1, e0, e8, e7, e5, e3, e41, e14, e20, e23, e21, e24, e30, e36, e12, e15, e16, e19, e25, e31, e34, e35, e32, e29]) (by decide)

theorem q10_29 : qGoal base v10 e29 :=
  qIndexed_sound base (p:=[v10, v3, v2, v1, v0, v5, v8, v6, v4, v11, v15, v12, v14, v18, v22, v26, v24, v27, v23, v19, v16, v17, v13, v9, v25, v21, v20])
    (q:=[e40, e2, e1, e0, e8, e7, e5, e3, e41, e14, e17, e16, e19, e25, e31, e34, e35, e32, e26, e23, e21, e18, e12, e36, e30, e27]) (by decide)

theorem q10_30 : qGoal base v10 e30 :=
  qIndexed_sound base (p:=[v10, v3, v2, v1, v0, v5, v8, v6, v4, v11, v26, v22, v18, v14, v12, v15, v19, v16, v17, v13, v9, v25, v24, v27, v23, v20, v21])
    (q:=[e40, e2, e1, e0, e8, e7, e5, e3, e41, e37, e31, e25, e19, e16, e17, e20, e23, e21, e18, e12, e36, e33, e35, e32, e29, e27]) (by decide)

theorem q10_31 : qGoal base v10 e31 :=
  qIndexed_sound base (p:=[v10, v3, v2, v1, v0, v5, v8, v6, v4, v11, v26, v24, v27, v23, v19, v15, v12, v14, v18, v16, v17, v13, v9, v25, v21, v20, v22])
    (q:=[e40, e2, e1, e0, e8, e7, e5, e3, e41, e37, e34, e35, e32, e26, e20, e17, e16, e19, e22, e21, e18, e12, e36, e30, e27, e28]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
