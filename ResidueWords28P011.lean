import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem p1_5 : pGoal base e1 e5 :=
  pIndexed_sound base (p:=[v1, v0, v5, v7, v2, v3, v10, v14, v12, v13, v9, v25, v24, v26, v22, v18, v16, v17, v21, v20, v23, v19, v15, v11, v4, v6])
    (q:=[e0, e8, e4, e10, e2, e40, e13, e16, e15, e12, e36, e33, e34, e31, e25, e22, e21, e24, e27, e29, e26, e20, e14, e41, e3]) (by decide)

theorem p1_6 : pGoal base e1 e6 :=
  pIndexed_sound base (p:=[v1, v0, v5, v8, v6, v4, v11, v15, v19, v23, v20, v21, v17, v16, v18, v22, v26, v24, v25, v9, v13, v12, v14, v10, v3, v2, v7])
    (q:=[e0, e8, e7, e5, e3, e41, e14, e20, e26, e29, e27, e24, e21, e22, e25, e31, e34, e33, e36, e12, e15, e16, e13, e40, e2, e10]) (by decide)

theorem p1_7 : pGoal base e1 e7 :=
  pIndexed_sound base (p:=[v1, v0, v5, v7, v2, v3, v10, v14, v12, v13, v9, v25, v24, v26, v22, v18, v16, v17, v21, v20, v23, v19, v15, v11, v4, v6, v8])
    (q:=[e0, e8, e4, e10, e2, e40, e13, e16, e15, e12, e36, e33, e34, e31, e25, e22, e21, e24, e27, e29, e26, e20, e14, e41, e3, e5]) (by decide)

theorem p1_8 : pGoal base e1 e8 :=
  pIndexed_sound base (p:=[v1, v6, v8, v3, v2, v7, v4, v11, v15, v19, v23, v20, v21, v17, v16, v18, v22, v26, v24, v27, v10, v14, v12, v13, v9, v0])
    (q:=[e9, e5, e11, e2, e10, e6, e41, e14, e20, e26, e29, e27, e24, e21, e22, e25, e31, e34, e35, e38, e13, e16, e15, e12, e39]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
