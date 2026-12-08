import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem p30_40 : pGoal base e30 e40 :=
  pIndexed_sound base (p:=[v21, v17, v16, v18, v14, v10, v27, v24, v25, v9, v13, v12, v15, v19, v23, v20, v22, v26, v11, v4, v6, v8, v5, v0, v1, v2, v3])
    (q:=[e24, e21, e22, e19, e13, e38, e35, e33, e36, e12, e15, e17, e20, e26, e29, e28, e31, e37, e41, e3, e5, e7, e8, e0, e1, e2]) (by decide)

theorem p30_41 : pGoal base e30 e41 :=
  pIndexed_sound base (p:=[v21, v17, v16, v19, v15, v11, v26, v24, v25, v9, v13, v12, v14, v18, v22, v20, v23, v27, v10, v3, v2, v1, v0, v5, v8, v6, v4])
    (q:=[e24, e21, e23, e20, e14, e37, e34, e33, e36, e12, e15, e16, e19, e25, e28, e29, e32, e38, e40, e2, e1, e0, e8, e7, e5, e3]) (by decide)

theorem p31_32 : pGoal base e31 e32 :=
  pIndexed_sound base (p:=[v22, v20, v21, v25, v9, v0, v1, v2, v3, v8, v5, v7, v4, v11, v26, v24, v27, v10, v14, v18, v16, v17, v13, v12, v15, v19, v23])
    (q:=[e28, e27, e30, e36, e39, e0, e1, e2, e11, e7, e4, e6, e41, e37, e34, e35, e38, e13, e19, e22, e21, e18, e15, e17, e20, e26]) (by decide)

theorem p31_33 : pGoal base e31 e33 :=
  pIndexed_sound base (p:=[v22, v20, v21, v25, v9, v13, v17, v16, v18, v14, v12, v15, v19, v23, v27, v10, v3, v2, v1, v0, v5, v8, v6, v4, v11, v26, v24])
    (q:=[e28, e27, e30, e36, e12, e18, e21, e22, e19, e16, e17, e20, e26, e32, e38, e40, e2, e1, e0, e8, e7, e5, e3, e41, e37, e34]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
