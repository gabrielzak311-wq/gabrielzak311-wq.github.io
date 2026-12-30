/* =========================================================================
       1. KOMPLETNÍ ŠACHOVÝ ENGINE (0x88, Zobrist TT, Tapered Eval, PVS, LMR, NMP)
       -------------------------------------------------------------------------
       Celý engine je zabalen do jediné izolované tovární funkce bez vnějších
       závislostí, takže ji lze bez duplikace kódu vložit do Web Workeru přes
       Blob URL i používat přímo v hlavním vlákně pro pravidla, notaci a fallback.
       ========================================================================= */
    function createChessEngine() {
      // Kódování figurek: bit 3 = barva (0 = bílý, 8 = černý), bity 0..2 = typ (1..6)
      const EMPTY = 0;
      const PAWN = 1, KNIGHT = 2, BISHOP = 3, ROOK = 4, QUEEN = 5, KING = 6;
      const WHITE = 0, BLACK = 8;

      const WP = WHITE | PAWN, WN = WHITE | KNIGHT, WB = WHITE | BISHOP;
      const WR = WHITE | ROOK, WQ = WHITE | QUEEN, WK = WHITE | KING;
      const BP = BLACK | PAWN, BN = BLACK | KNIGHT, BB = BLACK | BISHOP;
      const BR = BLACK | ROOK, BQ = BLACK | QUEEN, BK = BLACK | KING;

      // Bitové masky práv na rošádu
      const CASTLE_WK = 1, CASTLE_WQ = 2, CASTLE_BK = 4, CASTLE_BQ = 8;

      // Příznaky zakódované v jednom 32bitovém tahu
      const FLAG_EP = 1 << 25;
      const FLAG_CASTLE = 1 << 26;
      const FLAG_PAWN_DOUBLE = 1 << 27;

      const START_FEN = "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1";

      const INF = 100000;
      const MATE_SCORE = 30000;
      const MATE_THRESHOLD = 28500;
      const MAX_PLY = 96;
      const MAX_STACK = 1024;

      // Konstanty Transposition Tabulky (2^20 = 1 048 576 záznamů)
      const TT_SIZE = 1 << 20;
      const TT_MASK = TT_SIZE - 1;
      const TT_EMPTY = 0;
      const TT_EXACT = 1;
      const TT_ALPHA = 2; // Horní mez (fail-low)
      const TT_BETA = 3;  // Dolní mez (fail-high)

      // Pomocné převody 0x88 souřadnic (r=0 je 8. řada, r=7 je 1. řada)
      const sq0x88 = (r, c) => (r << 4) | c;
      const rankOf = (sq) => sq >> 4;
      const fileOf = (sq) => sq & 7;
      const onBoard = (sq) => (sq & 0x88) === 0;
      const to64 = (sq) => ((sq >> 4) << 3) | (sq & 7);

      const encodeMove = (from, to, moved, captured, promo, flags) =>
        from | (to << 7) | (moved << 14) | (captured << 18) | (promo << 22) | flags;
      const mFrom = (m) => m & 0x7f;
      const mTo = (m) => (m >> 7) & 0x7f;
      const mMoved = (m) => (m >> 14) & 0x0f;
      const mCap = (m) => (m >> 18) & 0x0f;
      const mPromo = (m) => (m >> 22) & 0x07;

      const CHAR_TO_PIECE = {
        P: WP, N: WN, B: WB, R: WR, Q: WQ, K: WK,
        p: BP, n: BN, b: BB, r: BR, q: BQ, k: BK,
      };
      const PIECE_TO_CHAR = {
        [WP]: "P", [WN]: "N", [WB]: "B", [WR]: "R", [WQ]: "Q", [WK]: "K",
        [BP]: "p", [BN]: "n", [BB]: "b", [BR]: "r", [BQ]: "q", [BK]: "k",
      };
      const PROMO_CHAR = { 0: "", 2: "n", 3: "b", 4: "r", 5: "q" };
      const CHAR_TO_PROMO = { n: 2, b: 3, r: 4, q: 5 };
      const FILES = "abcdefgh";

      function sqToUci(sq) {
        return FILES[fileOf(sq)] + (8 - rankOf(sq));
      }

      function uciToSq(str) {
        const c = str.charCodeAt(0) - 97;
        const r = 8 - (str.charCodeAt(1) - 48);
        return sq0x88(r, c);
      }

      function moveToUci(m) {
        if (!m) return "";
        return sqToUci(mFrom(m)) + sqToUci(mTo(m)) + PROMO_CHAR[mPromo(m)];
      }

      // Směry pohybu v 0x88 reprezentaci
      const KNIGHT_DIRS = [-33, -31, -18, -14, 14, 18, 31, 33];
      const BISHOP_DIRS = [-17, -15, 15, 17];
      const ROOK_DIRS = [-16, -1, 1, 16];
      const KING_DIRS = [-17, -16, -15, -1, 1, 15, 16, 17];

      // Předpočítaná maska pro odebírání rošádových práv po pohybu či braní
      const CASTLE_MASK = new Int8Array(128);
      CASTLE_MASK.fill(15);
      CASTLE_MASK[sq0x88(7, 4)] = 15 & ~(CASTLE_WK | CASTLE_WQ);
      CASTLE_MASK[sq0x88(7, 7)] = 15 & ~CASTLE_WK;
      CASTLE_MASK[sq0x88(7, 0)] = 15 & ~CASTLE_WQ;
      CASTLE_MASK[sq0x88(0, 4)] = 15 & ~(CASTLE_BK | CASTLE_BQ);
      CASTLE_MASK[sq0x88(0, 7)] = 15 & ~CASTLE_BK;
      CASTLE_MASK[sq0x88(0, 0)] = 15 & ~CASTLE_BQ;

      // Váhy fází hry pro plynulé hodnocení (tapered eval)
      const PHASE_WEIGHT = [0, 0, 1, 1, 2, 4, 0];
      const MAX_PHASE = 24;

      // Hodnoty figur pro střední hru (MG) a koncovku (EG) — inspirováno PeSTO
      const MG_VAL = [0, 82, 337, 365, 477, 1025, 0];
      const EG_VAL = [0, 94, 281, 297, 512, 936, 0];
      const MVV_VAL = [0, 100, 320, 340, 500, 950, 20000];

      // Poziční tabulky (z pohledu bílého: index 0 = a8, index 63 = h1)
      const MG_PST = [
        null,
        // Pěšec MG
        [
            0,   0,   0,   0,   0,   0,  0,   0,
           98, 134,  61,  95,  68, 126, 34, -11,
           -6,   7,  26,  31,  65,  56, 25, -20,
          -14,  13,   6,  21,  23,  12, 17, -23,
          -27,  -2,  -5,  12,  17,   6, 10, -25,
          -26,  -4,  -4, -10,   3,   3, 33, -12,
          -35,  -1, -20, -23, -15,  24, 38, -22,
            0,   0,   0,   0,   0,   0,  0,   0
        ],
        // Jezdec MG
        [
          -167, -89, -34, -49,  61, -97, -15, -107,
           -73, -41,  72,  36,  23,  62,   7,  -17,
           -47,  60,  37,  65,  84, 129,  73,   44,
            -9,  17,  19,  53,  37,  69,  18,   22,
           -13,   4,  16,  13,  28,  19,  21,   -8,
           -23,  -9,  12,  10,  19,  17,  25,  -16,
           -29, -53, -12,  -3,  -1,  18, -14,  -19,
          -105, -21, -58, -33, -17, -28, -19,  -23
        ],
        // Střelec MG
        [
          -29,   4, -82, -37, -25, -42,   7,  -8,
          -26,  16, -18, -13,  30,  59,  18, -47,
          -16,  37,  43,  40,  35,  50,  37,  -2,
           -4,   5,  19,  50,  37,  37,   7,  -2,
           -6,  13,  13,  26,  34,  12,  10,   4,
            0,  15,  15,  15,  14,  27,  18,  10,
            4,  15,  16,   0,   7,  21,  33,   1,
          -33,  -3, -14, -21, -13, -12, -39, -21
        ],
        // Věž MG
        [
           32,  42,  32,  51, 63,  9,  31,  43,
           27,  32,  58,  62, 80, 67,  26,  44,
           -5,  19,  26,  36, 17, 45,  61,  16,
          -24, -11,   7,  26, 24, 35,  -8, -20,
          -36, -26, -12,  -1,  9, -7,   6, -23,
          -45, -25, -16, -17,  3,  0,  -5, -33,
          -44, -16, -20,  -9, -1, 11,  -6, -71,
          -19, -13,   1,  17, 16,  7, -37, -26
        ],
        // Dáma MG
        [
          -28,   0,  29,  12,  59,  44,  43,  45,
          -24, -39,  -5,   1, -16,  57,  28,  54,
          -13, -17,   7,   8,  29,  56,  47,  57,
          -27, -27, -16, -16,  -1,  17,  -2,   1,
           -9, -26,  -9, -10,  -2,  -4,   3,  -3,
          -14,   2, -11,  -2,  -5,   2,  14,   5,
          -35,  -8,  11,   2,   8,  15,  -3,   1,
           -1, -18,  -9,  10, -15, -25, -31, -50
        ],
        // Král MG
        [
          -65,  23,  16, -15, -56, -34,   2,  13,
           29,  -1, -20,  -7,  -8,  -4, -38, -29,
           -9,  24,   2, -16, -20,   6,  22, -22,
          -17, -20, -12, -27, -30, -25, -14, -36,
          -49,  -1, -27, -39, -46, -44, -33, -51,
          -14, -14, -22, -46, -44, -30, -15, -27,
            1,   7,  -8, -64, -43, -16,   9,   8,
          -15,  36,  12, -54,   8, -28,  24,  14
        ]
      ];

      const EG_PST = [
        null,
        // Pěšec EG
        [
            0,   0,   0,   0,   0,   0,   0,   0,
          178, 173, 158, 134, 147, 132, 165, 187,
           94, 100,  85,  67,  56,  53,  82,  84,
           32,  24,  13,   5,  -2,   4,  17,  17,
           13,   9,  -3,  -7,  -7,  -8,   3,  -1,
            4,   7,  -6,   1,   0,  -5,  -1,  -8,
           13,   8,   8,  10,  13,   0,   2,  -7,
            0,   0,   0,   0,   0,   0,   0,   0
        ],
        // Jezdec EG
        [
          -58, -38, -13, -28, -31, -27, -63, -99,
          -25,  -8, -25,  -2,  -9, -25, -24, -52,
          -24, -20,  10,   9,  -1,  -9, -19, -41,
          -17,   3,  22,  22,  22,  11,   8, -18,
          -18,  -6,  16,  25,  16,  17,   4, -18,
          -23,  -3,  -1,  15,  10,  -3, -20, -22,
          -42, -20, -10,  -5,  -2, -20, -23, -44,
          -29, -51, -23, -15, -22, -18, -50, -64
        ],
        // Střelec EG
        [
          -14, -21, -11,  -8, -7,  -9, -17, -24,
           -8,  -4,   7, -12, -3, -13,  -4, -14,
            2,  -8,   0,  -1, -2,   6,   0,   4,
           -3,   9,  12,   9, 14,  10,   3,   2,
           -6,   3,  13,  19,  7,  10,  -3,  -9,
          -12,  -3,   8,  10, 13,   3,  -7, -15,
          -14, -18,  -7,  -1,  4,  -9, -15, -27,
          -23,  -9, -23,  -5, -9, -16,  -5, -17
        ],
        // Věž EG
        [
          13, 10, 18, 15, 12,  12,   8,   5,
          11, 13, 13, 11, -3,   3,   8,   3,
           7,  7,  7,  5,  4,  -3,  -5,  -3,
           4,  3, 13,  1,  2,   1,  -1,   2,
           3,  5,  8,  4, -5,  -6,  -8, -11,
          -4,  0, -5, -1, -7, -12,  -8, -16,
          -6, -6,  0,  2, -9,  -9, -11,  -3,
          -9,  2,  3, -1, -5, -13,   4, -20
        ],
        // Dáma EG
        [
           -9,  22,  22,  27,  27,  19,  10,  20,
          -17,  20,  32,  41,  58,  25,  30,   0,
          -20,   6,   9,  49,  47,  35,  19,   9,
            3,  22,  24,  45,  57,  40,  57,  36,
          -18,  28,  19,  47,  31,  34,  39,  23,
          -16, -27,  15,   6,   9,  17,  10,   5,
          -22, -23, -30, -16, -16, -23, -36, -32,
          -33, -28, -22, -43,  -5, -32, -20, -41
        ],
        // Král EG
        [
          -74, -35, -18, -18, -11,  15,   4, -17,
          -12,  17,  14,  17,  17,  38,  23,  11,
           10,  17,  23,  15,  20,  45,  44,  13,
           -8,  22,  24,  27,  26,  33,  26,   3,
          -18,  -4,  21,  24,  27,  23,   9, -11,
          -19,  -3,  11,  21,  23,  16,   7,  -9,
          -27, -11,   4,  13,  14,   4,  -5,  -17,
          -53, -34, -21, -11, -28, -14, -24, -43
        ]
      ];

      // Bonus pro volné pěšce podle pokročilosti (index 0..7 = řada z pohledu pěšce)
      const PASSED_MG = [0, 5, 12, 22, 42, 75, 125, 0];
      const PASSED_EG = [0, 10, 22, 40, 72, 120, 195, 0];

      // Deterministický PRNG (xorshift32) pro konzistentní Zobrist klíče
      let rngState = 0x9e3779b9;
      function nextRand32() {
        let x = rngState | 0;
        x ^= x << 13;
        x ^= x >>> 17;
        x ^= x << 5;
        rngState = x | 0;
        return x | 0;
      }

      const zPieceHi = Array.from({ length: 16 }, () => new Int32Array(128));
      const zPieceLo = Array.from({ length: 16 }, () => new Int32Array(128));
      for (let p = 0; p < 16; p++) {
        for (let s = 0; s < 128; s++) {
          zPieceHi[p][s] = nextRand32();
          zPieceLo[p][s] = nextRand32();
        }
      }
      const zCastleHi = new Int32Array(16);
      const zCastleLo = new Int32Array(16);
      for (let i = 0; i < 16; i++) {
        zCastleHi[i] = nextRand32();
        zCastleLo[i] = nextRand32();
      }
      const zEpHi = new Int32Array(8);
      const zEpLo = new Int32Array(8);
      for (let i = 0; i < 8; i++) {
        zEpHi[i] = nextRand32();
        zEpLo[i] = nextRand32();
      }
      const zSideHi = nextRand32();
      const zSideLo = nextRand32();

      // Alokace Transposition Tabulky (rychlá paralelní typovaná pole)
      const ttHashHi = new Int32Array(TT_SIZE);
      const ttHashLo = new Int32Array(TT_SIZE);
      const ttScore = new Int32Array(TT_SIZE);
      const ttMove = new Int32Array(TT_SIZE);
      const ttDepth = new Int8Array(TT_SIZE);
      const ttFlag = new Uint8Array(TT_SIZE);
      const ttGen = new Uint8Array(TT_SIZE);
      let searchGen = 0;

      // Stav šachovnice
      const board = new Int8Array(128);
      let side = WHITE;
      let castling = 15;
      let epSq = -1;
      let halfmoveClock = 0;
      let fullmoveNumber = 1;
      let kingSqW = sq0x88(7, 4);
      let kingSqB = sq0x88(0, 4);
      let hashHi = 0;
      let hashLo = 0;

      // Zásobník historie pro okamžitý undo bez alokací
      const uMove = new Int32Array(MAX_STACK);
      const uCastle = new Int8Array(MAX_STACK);
      const uEp = new Int16Array(MAX_STACK);
      const uHalf = new Int16Array(MAX_STACK);
      const uHashHi = new Int32Array(MAX_STACK);
      const uHashLo = new Int32Array(MAX_STACK);
      const uKingW = new Int16Array(MAX_STACK);
      const uKingB = new Int16Array(MAX_STACK);
      let histLen = 0;

      // Zásobník hashů pozic pro detekci opakování
      const posHi = new Int32Array(MAX_STACK);
      const posLo = new Int32Array(MAX_STACK);
      let posLen = 0;

      // Pracovní pole pro vyhledávání (zero-GC)
      const moveBuf = Array.from({ length: MAX_PLY + 4 }, () => new Int32Array(256));
      const scoreBuf = Array.from({ length: MAX_PLY + 4 }, () => new Int32Array(256));
      const pvTable = Array.from({ length: MAX_PLY + 4 }, () => new Int32Array(MAX_PLY + 4));
      const pvLen = new Int32Array(MAX_PLY + 4);
      const killers = new Int32Array((MAX_PLY + 4) * 2);
      const historyHeur = new Int32Array(2 * 128 * 128);

      // Telemetrie aktuálního hledání
      let nodes = 0;
      let ttProbes = 0;
      let ttHits = 0;
      let searchStart = 0;
      let searchDeadline = 0;
      let aborted = false;
      let trickyMode = false;
      let rageMode = false;
      let learnerMode = false;
      let drawMode = false;
      let predictedHumanMoves = [];
      let activeOnProgress = null;
      let activeTargetDepth = 0;
      let activeIterDepth = 0;
      let activeDoneDepth = 0;
      let activeBestUci = "";
      let activeBestScoreWhite = 0;
      let activeBestPv = [];
      let lastProgressMs = 0;

      // Pomocná pole pro hodnocení pěšcové struktury
      const wPawnMinR = new Int8Array(8);
      const bPawnMaxR = new Int8Array(8);
      const wPawnCnt = new Int8Array(8);
      const bPawnCnt = new Int8Array(8);

      function computeHash() {
        let hi = 0;
        let lo = 0;
        for (let r = 0; r < 8; r++) {
          const base = r << 4;
          for (let c = 0; c < 8; c++) {
            const sq = base | c;
            const p = board[sq];
            if (p) {
              hi ^= zPieceHi[p][sq];
              lo ^= zPieceLo[p][sq];
            }
          }
        }
        hi ^= zCastleHi[castling];
        lo ^= zCastleLo[castling];
        if (epSq !== -1) {
          const f = fileOf(epSq);
          hi ^= zEpHi[f];
          lo ^= zEpLo[f];
        }
        if (side === BLACK) {
          hi ^= zSideHi;
          lo ^= zSideLo;
        }
        hashHi = hi | 0;
        hashLo = lo | 0;
      }

      function clearTT() {
        ttFlag.fill(0);
        searchGen = 0;
      }

      function loadFen(fen) {
        if (!fen || typeof fen !== "string") return false;
        const parts = fen.trim().split(/\s+/);
        if (parts.length < 2) return false;

        board.fill(EMPTY);
        const rows = parts[0].split("/");
        if (rows.length !== 8) return false;

        let foundWK = -1;
        let foundBK = -1;
        for (let r = 0; r < 8; r++) {
          let c = 0;
          const rowStr = rows[r];
          for (let i = 0; i < rowStr.length; i++) {
            const ch = rowStr[i];
            if (ch >= "1" && ch <= "8") {
              c += ch.charCodeAt(0) - 48;
            } else {
              const p = CHAR_TO_PIECE[ch];
              if (!p || c > 7) return false;
              const sq = sq0x88(r, c);
              board[sq] = p;
              if (p === WK) foundWK = sq;
              else if (p === BK) foundBK = sq;
              c++;
            }
          }
          if (c !== 8) return false;
        }
        if (foundWK === -1 || foundBK === -1) return false;

        kingSqW = foundWK;
        kingSqB = foundBK;
        side = parts[1] === "b" ? BLACK : WHITE;

        castling = 0;
        const cStr = parts[2] || "-";
        if (cStr.includes("K") && board[sq0x88(7, 4)] === WK && board[sq0x88(7, 7)] === WR) castling |= CASTLE_WK;
        if (cStr.includes("Q") && board[sq0x88(7, 4)] === WK && board[sq0x88(7, 0)] === WR) castling |= CASTLE_WQ;
        if (cStr.includes("k") && board[sq0x88(0, 4)] === BK && board[sq0x88(0, 7)] === BR) castling |= CASTLE_BK;
        if (cStr.includes("q") && board[sq0x88(0, 4)] === BK && board[sq0x88(0, 0)] === BR) castling |= CASTLE_BQ;

        epSq = -1;
        if (parts[3] && parts[3] !== "-" && parts[3].length === 2) {
          const sq = uciToSq(parts[3]);
          if (onBoard(sq)) epSq = sq;
        }

        halfmoveClock = parts[4] ? Math.max(0, parseInt(parts[4], 10) || 0) : 0;
        fullmoveNumber = parts[5] ? Math.max(1, parseInt(parts[5], 10) || 1) : 1;

        histLen = 0;
        computeHash();
        posHi[0] = hashHi;
        posLo[0] = hashLo;
        posLen = 1;
        return true;
      }

      function getFen() {
        let out = "";
        for (let r = 0; r < 8; r++) {
          let empty = 0;
          for (let c = 0; c < 8; c++) {
            const p = board[sq0x88(r, c)];
            if (!p) empty++;
            else {
              if (empty) {
                out += empty;
                empty = 0;
              }
              out += PIECE_TO_CHAR[p];
            }
          }
          if (empty) out += empty;
          if (r < 7) out += "/";
        }
        out += side === WHITE ? " w " : " b ";
        let cStr = "";
        if (castling & CASTLE_WK) cStr += "K";
        if (castling & CASTLE_WQ) cStr += "Q";
        if (castling & CASTLE_BK) cStr += "k";
        if (castling & CASTLE_BQ) cStr += "q";
        out += (cStr || "-") + " ";
        out += epSq !== -1 ? sqToUci(epSq) : "-";
        out += " " + halfmoveClock + " " + fullmoveNumber;
        return out;
      }

      // Test útoku na pole `sq` barvou `byColor`
      function isSquareAttacked(sq, byColor) {
        // Pěšci
        const pawn = byColor | PAWN;
        if (byColor === WHITE) {
          let s = sq + 15;
          if (onBoard(s) && board[s] === pawn) return true;
          s = sq + 17;
          if (onBoard(s) && board[s] === pawn) return true;
        } else {
          let s = sq - 15;
          if (onBoard(s) && board[s] === pawn) return true;
          s = sq - 17;
          if (onBoard(s) && board[s] === pawn) return true;
        }

        // Jezdci
        const knight = byColor | KNIGHT;
        for (let i = 0; i < 8; i++) {
          const s = sq + KNIGHT_DIRS[i];
          if (onBoard(s) && board[s] === knight) return true;
        }

        // Král
        const king = byColor | KING;
        for (let i = 0; i < 8; i++) {
          const s = sq + KING_DIRS[i];
          if (onBoard(s) && board[s] === king) return true;
        }

        // Věž / Dáma (ortogonálně)
        const rook = byColor | ROOK;
        const queen = byColor | QUEEN;
        for (let i = 0; i < 4; i++) {
          const d = ROOK_DIRS[i];
          let s = sq + d;
          while (onBoard(s)) {
            const p = board[s];
            if (p) {
              if (p === rook || p === queen) return true;
              break;
            }
            s += d;
          }
        }

        // Střelec / Dáma (diagonálně)
        const bishop = byColor | BISHOP;
        for (let i = 0; i < 4; i++) {
          const d = BISHOP_DIRS[i];
          let s = sq + d;
          while (onBoard(s)) {
            const p = board[s];
            if (p) {
              if (p === bishop || p === queen) return true;
              break;
            }
            s += d;
          }
        }

        return false;
      }

      function isInCheck(color) {
        const kSq = color === WHITE ? kingSqW : kingSqB;
        return isSquareAttacked(kSq, color ^ 8);
      }

      function hasNonPawnMaterial(color) {
        for (let r = 0; r < 8; r++) {
          const base = r << 4;
          for (let c = 0; c < 8; c++) {
            const p = board[base | c];
            if (p && (p & 8) === color) {
              const pt = p & 7;
              if (pt >= KNIGHT && pt <= QUEEN) return true;
            }
          }
        }
        return false;
      }

      // Vykonání tahu s inkrementální aktualizací Zobrist hashe
      function makeMove(m) {
        const from = mFrom(m);
        const to = mTo(m);
        const moved = mMoved(m);
        const cap = mCap(m);
        const promo = mPromo(m);
        const movingSide = side;

        uMove[histLen] = m;
        uCastle[histLen] = castling;
        uEp[histLen] = epSq;
        uHalf[histLen] = halfmoveClock;
        uHashHi[histLen] = hashHi;
        uHashLo[histLen] = hashLo;
        uKingW[histLen] = kingSqW;
        uKingB[histLen] = kingSqB;
        histLen++;

        let hi = hashHi;
        let lo = hashLo;

        // Odstranit starý en passant z hashe
        if (epSq !== -1) {
          const f = fileOf(epSq);
          hi ^= zEpHi[f];
          lo ^= zEpLo[f];
        }
        // Odstranit stará práva na rošádu
        hi ^= zCastleHi[castling];
        lo ^= zCastleLo[castling];

        // Odebrat figurku ze startovního pole
        board[from] = EMPTY;
        hi ^= zPieceHi[moved][from];
        lo ^= zPieceLo[moved][from];

        // Braní (normální vs. en passant)
        if (m & FLAG_EP) {
          const capSq = movingSide === WHITE ? to + 16 : to - 16;
          board[capSq] = EMPTY;
          hi ^= zPieceHi[cap][capSq];
          lo ^= zPieceLo[cap][capSq];
        } else if (cap) {
          hi ^= zPieceHi[cap][to];
          lo ^= zPieceLo[cap][to];
        }

        // Umístění (případně po proměně pěšce)
        const placed = promo ? (movingSide | promo) : moved;
        board[to] = placed;
        hi ^= zPieceHi[placed][to];
        lo ^= zPieceLo[placed][to];

        // Přesun věže při rošádě
        if (m & FLAG_CASTLE) {
          let rFrom, rTo;
          if (to > from) {
            rFrom = from + 3;
            rTo = from + 1;
          } else {
            rFrom = from - 4;
            rTo = from - 1;
          }
          const rook = board[rFrom];
          board[rFrom] = EMPTY;
          board[rTo] = rook;
          hi ^= zPieceHi[rook][rFrom] ^ zPieceHi[rook][rTo];
          lo ^= zPieceLo[rook][rFrom] ^ zPieceLo[rook][rTo];
        }

        // Aktualizace pozice krále
        if (moved === WK) kingSqW = to;
        else if (moved === BK) kingSqB = to;

        // Práva rošády
        castling &= CASTLE_MASK[from] & CASTLE_MASK[to];
        hi ^= zCastleHi[castling];
        lo ^= zCastleLo[castling];

        // Nové en passant pole
        if (m & FLAG_PAWN_DOUBLE) {
          epSq = (from + to) >> 1;
          const f = fileOf(epSq);
          hi ^= zEpHi[f];
          lo ^= zEpLo[f];
        } else {
          epSq = -1;
        }

        // Půltahové hodiny (pravidlo 50 tahů)
        if ((moved & 7) === PAWN || cap) halfmoveClock = 0;
        else halfmoveClock++;

        if (movingSide === BLACK) fullmoveNumber++;
        side = movingSide ^ 8;
        hi ^= zSideHi;
        lo ^= zSideLo;

        hashHi = hi | 0;
        hashLo = lo | 0;
        posHi[posLen] = hashHi;
        posLo[posLen] = hashLo;
        posLen++;
      }

      function undoMove() {
        posLen--;
        histLen--;
        const m = uMove[histLen];
        const from = mFrom(m);
        const to = mTo(m);
        const moved = mMoved(m);
        const cap = mCap(m);

        side ^= 8;
        if (side === BLACK) fullmoveNumber--;

        board[from] = moved;
        if (m & FLAG_EP) {
          board[to] = EMPTY;
          const capSq = side === WHITE ? to + 16 : to - 16;
          board[capSq] = cap;
        } else {
          board[to] = cap;
        }

        if (m & FLAG_CASTLE) {
          let rFrom, rTo;
          if (to > from) {
            rFrom = from + 3;
            rTo = from + 1;
          } else {
            rFrom = from - 4;
            rTo = from - 1;
          }
          board[rFrom] = board[rTo];
          board[rTo] = EMPTY;
        }

        castling = uCastle[histLen];
        epSq = uEp[histLen];
        halfmoveClock = uHalf[histLen];
        hashHi = uHashHi[histLen];
        hashLo = uHashLo[histLen];
        kingSqW = uKingW[histLen];
        kingSqB = uKingB[histLen];
      }

      // Prázdný tah (Null Move) pro Null-Move Pruning
      function makeNullMove() {
        uCastle[histLen] = castling;
        uEp[histLen] = epSq;
        uHalf[histLen] = halfmoveClock;
        uHashHi[histLen] = hashHi;
        uHashLo[histLen] = hashLo;
        histLen++;

        if (epSq !== -1) {
          const f = fileOf(epSq);
          hashHi ^= zEpHi[f];
          hashLo ^= zEpLo[f];
          epSq = -1;
        }
        halfmoveClock = 0; // Zabrání křížení detekce opakování přes prázdný tah
        side ^= 8;
        hashHi ^= zSideHi;
        hashLo ^= zSideLo;
        posHi[posLen] = hashHi;
        posLo[posLen] = hashLo;
        posLen++;
      }

      function undoNullMove() {
        posLen--;
        histLen--;
        side ^= 8;
        castling = uCastle[histLen];
        epSq = uEp[histLen];
        halfmoveClock = uHalf[histLen];
        hashHi = uHashHi[histLen];
        hashLo = uHashLo[histLen];
      }

      // Generátor pseudo-legálních tahů přímo do předalokovaného Int32Array
      function generateMoves(out, capturesOnly) {
        let count = 0;
        const opp = side ^ 8;
        const isWhite = side === WHITE;

        for (let r = 0; r < 8; r++) {
          const base = r << 4;
          for (let c = 0; c < 8; c++) {
            const sq = base | c;
            const p = board[sq];
            if (!p || (p & 8) !== side) continue;
            const pt = p & 7;

            if (pt === PAWN) {
              const dir = isWhite ? -16 : 16;
              const startR = isWhite ? 6 : 1;
              const promoR = isWhite ? 0 : 7;
              const oneSq = sq + dir;

              if (onBoard(oneSq) && !board[oneSq]) {
                if (rankOf(oneSq) === promoR) {
                  out[count++] = encodeMove(sq, oneSq, p, 0, QUEEN, 0);
                  if (!capturesOnly) {
                    out[count++] = encodeMove(sq, oneSq, p, 0, ROOK, 0);
                    out[count++] = encodeMove(sq, oneSq, p, 0, BISHOP, 0);
                    out[count++] = encodeMove(sq, oneSq, p, 0, KNIGHT, 0);
                  } else {
                    out[count++] = encodeMove(sq, oneSq, p, 0, KNIGHT, 0);
                  }
                } else if (!capturesOnly) {
                  out[count++] = encodeMove(sq, oneSq, p, 0, 0, 0);
                  if (r === startR) {
                    const twoSq = oneSq + dir;
                    if (!board[twoSq]) {
                      out[count++] = encodeMove(sq, twoSq, p, 0, 0, FLAG_PAWN_DOUBLE);
                    }
                  }
                }
              }

              // Diagonální braní a en passant
              for (let k = -1; k <= 1; k += 2) {
                const capSq = oneSq + k;
                if (!onBoard(capSq)) continue;
                const target = board[capSq];
                if (target && (target & 8) === opp) {
                  if (rankOf(capSq) === promoR) {
                    out[count++] = encodeMove(sq, capSq, p, target, QUEEN, 0);
                    out[count++] = encodeMove(sq, capSq, p, target, ROOK, 0);
                    out[count++] = encodeMove(sq, capSq, p, target, BISHOP, 0);
                    out[count++] = encodeMove(sq, capSq, p, target, KNIGHT, 0);
                  } else {
                    out[count++] = encodeMove(sq, capSq, p, target, 0, 0);
                  }
                } else if (capSq === epSq && !target) {
                  const epVictim = opp | PAWN;
                  out[count++] = encodeMove(sq, capSq, p, epVictim, 0, FLAG_EP);
                }
              }
            } else if (pt === KNIGHT) {
              for (let i = 0; i < 8; i++) {
                const to = sq + KNIGHT_DIRS[i];
                if (!onBoard(to)) continue;
                const target = board[to];
                if (!target) {
                  if (!capturesOnly) out[count++] = encodeMove(sq, to, p, 0, 0, 0);
                } else if ((target & 8) === opp) {
                  out[count++] = encodeMove(sq, to, p, target, 0, 0);
                }
              }
            } else if (pt === BISHOP || pt === ROOK || pt === QUEEN) {
              if (pt !== ROOK) {
                for (let i = 0; i < 4; i++) {
                  const d = BISHOP_DIRS[i];
                  let to = sq + d;
                  while (onBoard(to)) {
                    const target = board[to];
                    if (!target) {
                      if (!capturesOnly) out[count++] = encodeMove(sq, to, p, 0, 0, 0);
                    } else {
                      if ((target & 8) === opp) out[count++] = encodeMove(sq, to, p, target, 0, 0);
                      break;
                    }
                    to += d;
                  }
                }
              }
              if (pt !== BISHOP) {
                for (let i = 0; i < 4; i++) {
                  const d = ROOK_DIRS[i];
                  let to = sq + d;
                  while (onBoard(to)) {
                    const target = board[to];
                    if (!target) {
                      if (!capturesOnly) out[count++] = encodeMove(sq, to, p, 0, 0, 0);
                    } else {
                      if ((target & 8) === opp) out[count++] = encodeMove(sq, to, p, target, 0, 0);
                      break;
                    }
                    to += d;
                  }
                }
              }
            } else if (pt === KING) {
              for (let i = 0; i < 8; i++) {
                const to = sq + KING_DIRS[i];
                if (!onBoard(to)) continue;
                const target = board[to];
                if (!target) {
                  if (!capturesOnly) out[count++] = encodeMove(sq, to, p, 0, 0, 0);
                } else if ((target & 8) === opp) {
                  out[count++] = encodeMove(sq, to, p, target, 0, 0);
                }
              }
              // Rošáda
              if (!capturesOnly) {
                if (isWhite && sq === 0x74) {
                  if (
                    (castling & CASTLE_WK) &&
                    !board[0x75] && !board[0x76] && board[0x77] === WR &&
                    !isSquareAttacked(0x74, BLACK) &&
                    !isSquareAttacked(0x75, BLACK) &&
                    !isSquareAttacked(0x76, BLACK)
                  ) {
                    out[count++] = encodeMove(0x74, 0x76, WK, 0, 0, FLAG_CASTLE);
                  }
                  if (
                    (castling & CASTLE_WQ) &&
                    !board[0x73] && !board[0x72] && !board[0x71] && board[0x70] === WR &&
                    !isSquareAttacked(0x74, BLACK) &&
                    !isSquareAttacked(0x73, BLACK) &&
                    !isSquareAttacked(0x72, BLACK)
                  ) {
                    out[count++] = encodeMove(0x74, 0x72, WK, 0, 0, FLAG_CASTLE);
                  }
                } else if (!isWhite && sq === 0x04) {
                  if (
                    (castling & CASTLE_BK) &&
                    !board[0x05] && !board[0x06] && board[0x07] === BR &&
                    !isSquareAttacked(0x04, WHITE) &&
                    !isSquareAttacked(0x05, WHITE) &&
                    !isSquareAttacked(0x06, WHITE)
                  ) {
                    out[count++] = encodeMove(0x04, 0x06, BK, 0, 0, FLAG_CASTLE);
                  }
                  if (
                    (castling & CASTLE_BQ) &&
                    !board[0x03] && !board[0x02] && !board[0x01] && board[0x00] === BR &&
                    !isSquareAttacked(0x04, WHITE) &&
                    !isSquareAttacked(0x03, WHITE) &&
                    !isSquareAttacked(0x02, WHITE)
                  ) {
                    out[count++] = encodeMove(0x04, 0x02, BK, 0, 0, FLAG_CASTLE);
                  }
                }
              }
            }
          }
        }
        return count;
      }

      function generateLegalMovesList() {
        const tmp = new Int32Array(256);
        const n = generateMoves(tmp, false);
        const legal = [];
        const movingSide = side;
        for (let i = 0; i < n; i++) {
          const m = tmp[i];
          makeMove(m);
          if (!isInCheck(movingSide)) legal.push(m);
          undoMove();
        }
        return legal;
      }

      function isRepetitionInSearch() {
        const stop = Math.max(0, posLen - 1 - halfmoveClock);
        for (let i = posLen - 3; i >= stop; i -= 2) {
          if (posHi[i] === hashHi && posLo[i] === hashLo) return true;
        }
        return false;
      }

      function countRepetitions() {
        let cnt = 1;
        const stop = Math.max(0, posLen - 1 - halfmoveClock);
        for (let i = posLen - 3; i >= stop; i -= 2) {
          if (posHi[i] === hashHi && posLo[i] === hashLo) cnt++;
        }
        return cnt;
      }

      function isInsufficientMaterial() {
        let knights = 0;
        let bishops = 0;
        let bColor0 = -1;
        let sameColorB = true;
        for (let r = 0; r < 8; r++) {
          const base = r << 4;
          for (let c = 0; c < 8; c++) {
            const p = board[base | c];
            if (!p) continue;
            const pt = p & 7;
            if (pt === PAWN || pt === ROOK || pt === QUEEN) return false;
            if (pt === KNIGHT) {
              knights++;
              if (knights > 1) return false;
            } else if (pt === BISHOP) {
              bishops++;
              const sqCol = (r + c) & 1;
              if (bColor0 === -1) bColor0 = sqCol;
              else if (bColor0 !== sqCol) sameColorB = false;
            }
          }
        }
        if (knights === 0 && bishops === 0) return true;
        if (knights === 1 && bishops === 0) return true;
        if (knights === 0 && bishops === 1) return true;
        if (knights === 0 && bishops === 2 && sameColorB) return true;
        return false;
      }

      function getGameStatus() {
        const legal = generateLegalMovesList();
        if (legal.length === 0) {
          if (isInCheck(side)) {
            return { state: "checkmate", winner: side === WHITE ? "b" : "w" };
          }
          return { state: "stalemate", winner: null };
        }
        if (halfmoveClock >= 100) return { state: "draw_50", winner: null };
        if (isInsufficientMaterial()) return { state: "draw_material", winner: null };
        if (countRepetitions() >= 3) return { state: "draw_repetition", winner: null };
        return { state: "ongoing", winner: null };
      }

      // Tapered poziční hodnocení (z pohledu strany na tahu)
      function evaluate() {
        let mg = 0;
        let eg = 0;
        let phase = 0;
        let wBishops = 0;
        let bBishops = 0;

        wPawnCnt.fill(0);
        bPawnCnt.fill(0);
        wPawnMinR.fill(8);
        bPawnMaxR.fill(-1);

        for (let r = 0; r < 8; r++) {
          const base = r << 4;
          const rowIdxW = r << 3;
          const rowIdxB = (7 - r) << 3;
          for (let c = 0; c < 8; c++) {
            const p = board[base | c];
            if (!p) continue;
            const pt = p & 7;
            phase += PHASE_WEIGHT[pt];
            if ((p & 8) === WHITE) {
              const idx = rowIdxW | c;
              mg += MG_VAL[pt] + MG_PST[pt][idx];
              eg += EG_VAL[pt] + EG_PST[pt][idx];
              if (pt === BISHOP) wBishops++;
              else if (pt === PAWN) {
                wPawnCnt[c]++;
                if (r < wPawnMinR[c]) wPawnMinR[c] = r;
              }
            } else {
              const idx = rowIdxB | c;
              mg -= MG_VAL[pt] + MG_PST[pt][idx];
              eg -= EG_VAL[pt] + EG_PST[pt][idx];
              if (pt === BISHOP) bBishops++;
              else if (pt === PAWN) {
                bPawnCnt[c]++;
                if (r > bPawnMaxR[c]) bPawnMaxR[c] = r;
              }
            }
          }
        }

        // Dvojice střelců
        if (wBishops >= 2) { mg += 32; eg += 46; }
        if (bBishops >= 2) { mg -= 32; eg -= 46; }

        // Struktura pěšců (zdvojení, izolovaní, volní pěšci)
        for (let c = 0; c < 8; c++) {
          const wc = wPawnCnt[c];
          if (wc > 0) {
            if (wc > 1) { mg -= 12 * (wc - 1); eg -= 18 * (wc - 1); }
            const adj = (c > 0 ? wPawnCnt[c - 1] : 0) + (c < 7 ? wPawnCnt[c + 1] : 0);
            if (adj === 0) { mg -= 14; eg -= 12; }
          }
          const bc = bPawnCnt[c];
          if (bc > 0) {
            if (bc > 1) { mg += 12 * (bc - 1); eg += 18 * (bc - 1); }
            const adj = (c > 0 ? bPawnCnt[c - 1] : 0) + (c < 7 ? bPawnCnt[c + 1] : 0);
            if (adj === 0) { mg += 14; eg += 12; }
          }
        }

        // Volní pěšci a věže na otevřených sloupcích
        for (let r = 0; r < 8; r++) {
          const base = r << 4;
          for (let c = 0; c < 8; c++) {
            const p = board[base | c];
            if (!p) continue;
            const pt = p & 7;
            if (pt === PAWN) {
              if ((p & 8) === WHITE) {
                let passed = true;
                for (let fc = Math.max(0, c - 1); fc <= Math.min(7, c + 1); fc++) {
                  if (bPawnMaxR[fc] !== -1) {
                    let block = false;
                    for (let rr = r - 1; rr >= 1; rr--) {
                      if (board[sq0x88(rr, fc)] === BP) { block = true; break; }
                    }
                    if (block) { passed = false; break; }
                  }
                }
                if (passed) {
                  const adv = 7 - r;
                  mg += PASSED_MG[adv];
                  eg += PASSED_EG[adv];
                }
              } else {
                let passed = true;
                for (let fc = Math.max(0, c - 1); fc <= Math.min(7, c + 1); fc++) {
                  if (wPawnMinR[fc] < 8) {
                    let block = false;
                    for (let rr = r + 1; rr <= 6; rr++) {
                      if (board[sq0x88(rr, fc)] === WP) { block = true; break; }
                    }
                    if (block) { passed = false; break; }
                  }
                }
                if (passed) {
                  const adv = r;
                  mg -= PASSED_MG[adv];
                  eg -= PASSED_EG[adv];
                }
              }
            } else if (pt === ROOK) {
              if ((p & 8) === WHITE) {
                if (wPawnCnt[c] === 0) {
                  if (bPawnCnt[c] === 0) { mg += 22; eg += 12; }
                  else { mg += 11; eg += 6; }
                }
                if (r === 1) { mg += 18; eg += 24; }
              } else {
                if (bPawnCnt[c] === 0) {
                  if (wPawnCnt[c] === 0) { mg -= 22; eg -= 12; }
                  else { mg -= 11; eg -= 6; }
                }
                if (r === 6) { mg -= 18; eg -= 24; }
              }
            }
          }
        }

        // Jednoduchý pěšcový štít pro krále v střední hře
        if (phase > 6) {
          const wkf = fileOf(kingSqW);
          const wkr = rankOf(kingSqW);
          if (wkr >= 6 && (wkf <= 2 || wkf >= 5)) {
            let shield = 0;
            for (let fc = Math.max(0, wkf - 1); fc <= Math.min(7, wkf + 1); fc++) {
              if (board[sq0x88(wkr - 1, fc)] === WP) shield += 11;
              else if (wkr - 2 >= 0 && board[sq0x88(wkr - 2, fc)] === WP) shield += 5;
            }
            mg += shield;
          }
          const bkf = fileOf(kingSqB);
          const bkr = rankOf(kingSqB);
          if (bkr <= 1 && (bkf <= 2 || bkf >= 5)) {
            let shield = 0;
            for (let fc = Math.max(0, bkf - 1); fc <= Math.min(7, bkf + 1); fc++) {
              if (board[sq0x88(bkr + 1, fc)] === BP) shield += 11;
              else if (bkr + 2 <= 7 && board[sq0x88(bkr + 2, fc)] === BP) shield += 5;
            }
            mg -= shield;
          }
        }

        // Malý bonus za právo tahu (tempo)
        if (side === WHITE) { mg += 10; eg += 8; }
        else { mg -= 10; eg -= 8; }

        if (phase > MAX_PHASE) phase = MAX_PHASE;
        const scoreWhite = ((mg * phase + eg * (MAX_PHASE - phase)) / MAX_PHASE) | 0;
        return side === WHITE ? scoreWhite : -scoreWhite;
      }

      // Ohodnocení tahů pro efektivní alfa-beta řazení
      function scoreMoves(moves, scores, count, ttBest, ply) {
        const k1 = killers[ply * 2];
        const k2 = killers[ply * 2 + 1];
        const hBase = (side >> 3) << 14;
        for (let i = 0; i < count; i++) {
          const m = moves[i];
          if (m === ttBest) {
            scores[i] = 10000000;
            continue;
          }
          const cap = mCap(m);
          const promo = mPromo(m);
          if (cap) {
            const victim = MVV_VAL[cap & 7];
            const attacker = MVV_VAL[mMoved(m) & 7];
            scores[i] = 1000000 + victim * 16 - attacker + (promo ? 250000 : 0);
          } else if (promo) {
            scores[i] = 900000 + MVV_VAL[promo];
          } else if (m === k1) {
            scores[i] = 800000;
          } else if (m === k2) {
            scores[i] = 790000;
          } else {
            scores[i] = historyHeur[hBase | (mFrom(m) << 7) | mTo(m)];
          }
        }
      }

      // Inkrementální výběr nejlepšího zbývajícího tahu (rychlejší než full sort)
      function pickMove(moves, scores, idx, count) {
        let bestIdx = idx;
        let bestScore = scores[idx];
        for (let i = idx + 1; i < count; i++) {
          if (scores[i] > bestScore) {
            bestScore = scores[i];
            bestIdx = i;
          }
        }
        if (bestIdx !== idx) {
          const tm = moves[idx]; moves[idx] = moves[bestIdx]; moves[bestIdx] = tm;
          const ts = scores[idx]; scores[idx] = scores[bestIdx]; scores[bestIdx] = ts;
        }
      }

      function checkTime() {
        if (searchDeadline === 0 && !(activeOnProgress && activeIterDepth >= 7)) return;
        const now = Date.now();
        if (searchDeadline > 0 && now >= searchDeadline) {
          aborted = true;
          return;
        }
        // Živá aktualizace statistik uvnitř hlubokých větví (hloubka 7–20)
        if (activeOnProgress && activeIterDepth >= 7 && now - lastProgressMs >= 220) {
          lastProgressMs = now;
          const elapsed = Math.max(1, now - searchStart);
          activeOnProgress({
            depth: activeDoneDepth,
            searchingDepth: activeIterDepth,
            targetDepth: activeTargetDepth,
            bestMoveUci: activeBestUci,
            scoreWhite: activeBestScoreWhite,
            nodes,
            nps: Math.round((nodes * 1000) / elapsed),
            ttHitRate: ttProbes > 0 ? Math.round((ttHits * 100) / ttProbes) : 0,
            elapsedMs: elapsed,
            pvUci: activeBestPv,
          });
        }
      }

      function storeTT(depth, score, flag, bestMove, ply) {
        const idx = (hashLo ^ (hashHi >>> 1)) & TT_MASK;
        if (
          ttFlag[idx] === TT_EMPTY ||
          ttGen[idx] !== searchGen ||
          depth >= ttDepth[idx] ||
          flag === TT_EXACT
        ) {
          let storedScore = score;
          if (storedScore > MATE_THRESHOLD) storedScore += ply;
          else if (storedScore < -MATE_THRESHOLD) storedScore -= ply;
          ttHashHi[idx] = hashHi;
          ttHashLo[idx] = hashLo;
          ttScore[idx] = storedScore;
          ttMove[idx] = bestMove;
          ttDepth[idx] = depth;
          ttFlag[idx] = flag;
          ttGen[idx] = searchGen;
        }
      }

      // Quiescence search (braní, proměny, omezené tiché šachy a úniky ze šachu)
      function quiescence(alpha, beta, ply, checksLeft = 1) {
        if ((++nodes & 2047) === 0) checkTime();
        if (aborted) return 0;

        if (ply >= MAX_PLY) return evaluate();

        const inCheck = isInCheck(side);
        let standPat = -INF;
        if (!inCheck) {
          standPat = evaluate();
          if (standPat >= beta) return beta;
          if (standPat > alpha) alpha = standPat;
        }

        const moves = moveBuf[ply];
        const scores = scoreBuf[ply];
        const count = generateMoves(moves, !inCheck && checksLeft === 0);
        scoreMoves(moves, scores, count, 0, ply);

        let legalCount = 0;
        let hasAnyLegalMove = false;
        const movingSide = side;

        for (let i = 0; i < count; i++) {
          pickMove(moves, scores, i, count);
          const m = moves[i];
          const isQuiet = !mCap(m) && !mPromo(m);

          if (!inCheck && checksLeft === 0 && isQuiet) continue;

          // Jednoduchý delta pruning (jen mimo šach a ne pro proměny)
          if (!inCheck && !mPromo(m)) {
            const cap = mCap(m);
            if (cap && standPat + MVV_VAL[cap & 7] + 240 < alpha) continue;
          }

          makeMove(m);
          if (isInCheck(movingSide)) {
            undoMove();
            continue;
          }
          hasAnyLegalMove = true;
          const givesCheck = isInCheck(side);
          if (!inCheck && isQuiet && !givesCheck) {
            undoMove();
            continue;
          }
          legalCount++;

          const score = -quiescence(-beta, -alpha, ply + 1, 0);
          undoMove();
          if (aborted) return 0;

          if (score >= beta) return beta;
          if (score > alpha) alpha = score;
        }

        if (inCheck && legalCount === 0) {
          return -MATE_SCORE + ply;
        }
        if (!inCheck && !hasAnyLegalMove) {
          const allMoves = moveBuf[ply];
          const allCount = generateMoves(allMoves, false);
          for (let i = 0; i < allCount; i++) {
            const m = allMoves[i];
            makeMove(m);
            const legal = !isInCheck(movingSide);
            undoMove();
            if (legal) return alpha;
          }
          return 0;
        }
        return alpha;
      }

      // Negamax s PVS, Alpha-Beta, TT, Null-Move Pruning, RFP a LMR
      function negamax(depth, alpha, beta, ply, allowNull, isPv) {
        pvLen[ply] = 0;

        if ((++nodes & 2047) === 0) checkTime();
        if (aborted) return 0;

        // Kontrola remíz uvnitř stromu
        if (ply > 0) {
          if (halfmoveClock >= 100 || isInsufficientMaterial() || isRepetitionInSearch()) {
            return 0;
          }
        }

        const inCheck = isInCheck(side);
        // Rozšíření do hloubky při šachu (check extension)
        if (inCheck && ply < MAX_PLY - 4) depth++;

        if (depth <= 0 || ply >= MAX_PLY - 1) {
          return quiescence(alpha, beta, ply);
        }

        const origAlpha = alpha;
        let ttBest = 0;

        // Dotaz do Transposition Tabulky
        if (ply > 0) {
          ttProbes++;
          const idx = (hashLo ^ (hashHi >>> 1)) & TT_MASK;
          if (ttFlag[idx] !== TT_EMPTY && ttHashHi[idx] === hashHi && ttHashLo[idx] === hashLo) {
            ttHits++;
            ttBest = ttMove[idx];
            if (ttDepth[idx] >= depth && !isPv) {
              let ttVal = ttScore[idx];
              if (ttVal > MATE_THRESHOLD) ttVal -= ply;
              else if (ttVal < -MATE_THRESHOLD) ttVal += ply;
              const flag = ttFlag[idx];
              if (flag === TT_EXACT) return ttVal;
              if (flag === TT_BETA && ttVal >= beta) return ttVal;
              if (flag === TT_ALPHA && ttVal <= alpha) return ttVal;
            }
          }
        }

        // Statické hodnocení pro předběžné prořezávání
        const staticEval = !inCheck ? evaluate() : -INF;

        if (!trickyMode && !rageMode && !learnerMode && !inCheck && !isPv && ply > 0 && Math.abs(beta) < MATE_THRESHOLD) {
          // Reverse Futility Pruning (Static Null Move)
          if (depth <= 3 && staticEval - 110 * depth >= beta) {
            return staticEval;
          }

          // Razoring v hloubce 1
          if (depth === 1 && staticEval + 310 < alpha) {
            return quiescence(alpha, beta, ply);
          }

          // Null-Move Pruning (hloubka >= 3, s ochranou proti zugzwangu)
          if (!trickyMode && !rageMode && !learnerMode && allowNull && depth >= 3 && staticEval >= beta && hasNonPawnMaterial(side)) {
            const r = depth >= 6 ? 3 : 2;
            makeNullMove();
            const nullScore = -negamax(depth - 1 - r, -beta, -beta + 1, ply + 1, false, false);
            undoNullMove();
            if (aborted) return 0;
            if (nullScore >= beta && nullScore < MATE_THRESHOLD) {
              return beta;
            }
          }
        }

        const moves = moveBuf[ply];
        const scores = scoreBuf[ply];
        const count = generateMoves(moves, false);
        scoreMoves(moves, scores, count, ttBest, ply);

        let legalCount = 0;
        let bestMove = 0;
        let bestScore = -INF;
        const movingSide = side;
        const hBase = (movingSide >> 3) << 14;

        for (let i = 0; i < count; i++) {
          pickMove(moves, scores, i, count);
          const m = moves[i];
          const isCapture = mCap(m) !== 0;
          const isPromo = mPromo(m) !== 0;
          const isQuiet = !isCapture && !isPromo;

          // Futility pruning pro tiché tahy v mělkých větvích
          if (
            !trickyMode && !rageMode && !learnerMode &&
            !inCheck && !isPv && isQuiet && depth === 1 &&
            legalCount > 0 && Math.abs(alpha) < MATE_THRESHOLD &&
            staticEval + 240 <= alpha
          ) {
            continue;
          }

          makeMove(m);
          if (isInCheck(movingSide)) {
            undoMove();
            continue;
          }
          legalCount++;

          const givesCheck = isInCheck(side);
          let score;

          if (legalCount === 1) {
            score = -negamax(depth - 1, -beta, -alpha, ply + 1, true, isPv);
          } else {
            // Late Move Reductions (LMR)
            let reduction = 0;
            if (!trickyMode && !rageMode && !learnerMode && depth >= 3 && legalCount >= 4 && isQuiet && !inCheck && !givesCheck) {
              reduction = 1;
              if (depth >= 6 && legalCount >= 10) reduction = 2;
              if (depth >= 8 && legalCount >= 18) reduction = 3;
              if (isPv) reduction = Math.max(0, reduction - 1);
            }

            // Principal Variation Search (úzké okno)
            score = -negamax(depth - 1 - reduction, -alpha - 1, -alpha, ply + 1, true, false);

            // Pokud redukovaný tah vylepšil alfu, přepočítej v plné hloubce
            if (!aborted && score > alpha && reduction > 0) {
              score = -negamax(depth - 1, -alpha - 1, -alpha, ply + 1, true, false);
            }
            // Pokud tah překonal alfu uvnitř PV, přepočítej s plným oknem
            if (!aborted && score > alpha && score < beta) {
              score = -negamax(depth - 1, -beta, -alpha, ply + 1, true, isPv);
            }
          }

          undoMove();
          if (aborted) return 0;

          if (score > bestScore) {
            bestScore = score;
            bestMove = m;
          }

          if (score > alpha) {
            alpha = score;
            // Aktualizace trojúhelníkové PV tabulky
            pvTable[ply][0] = m;
            const childLen = pvLen[ply + 1];
            for (let j = 0; j < childLen; j++) {
              pvTable[ply][j + 1] = pvTable[ply + 1][j];
            }
            pvLen[ply] = childLen + 1;

            if (alpha >= beta) {
              if (isQuiet) {
                const kIdx = ply * 2;
                if (killers[kIdx] !== m) {
                  killers[kIdx + 1] = killers[kIdx];
                  killers[kIdx] = m;
                }
                const hIdx = hBase | (mFrom(m) << 7) | mTo(m);
                let val = historyHeur[hIdx] + depth * depth;
                if (val > 500000) val = 500000;
                historyHeur[hIdx] = val;
              }
              break;
            }
          }
        }

        if (legalCount === 0) {
          return inCheck ? -MATE_SCORE + ply : 0;
        }

        const flag = bestScore <= origAlpha ? TT_ALPHA : bestScore >= beta ? TT_BETA : TT_EXACT;
        storeTT(depth, bestScore, flag, bestMove, ply);
        return bestScore;
      }

      // Zahajovací kniha — zapsaná jako bezpečné sekvence UCI tahů
      const BOOK_LINES = [
        // Španělská (Ruy Lopez)
        "e2e4 e7e5 g1f3 b8c6 f1b5 a7a6 b5a4 g8f6 e1g1 f8e7 f1e1 b7b5 a4b3",
        "e2e4 e7e5 g1f3 b8c6 f1b5 g8f6 e1g1 f6e4",
        // Italská
        "e2e4 e7e5 g1f3 b8c6 f1c4 f8c5 c2c3 g8f6 d2d3",
        "e2e4 e7e5 g1f3 b8c6 f1c4 g8f6 d2d3 f8e7",
        // Ruská & Skotská
        "e2e4 e7e5 g1f3 g8f6 f3e5 d7d6 e5f3 f6e4",
        "e2e4 e7e5 g1f3 b8c6 d2d4 e5d4 f3d4",
        // Sicilská
        "e2e4 c7c5 g1f3 d7d6 d2d4 c5d4 f3d4 g8f6 b1c3 a7a6",
        "e2e4 c7c5 g1f3 b8c6 d2d4 c5d4 f3d4 g8f6 b1c3 e7e5",
        "e2e4 c7c5 g1f3 e7e6 d2d4 c5d4 f3d4 b8c6",
        // Francouzská
        "e2e4 e7e6 d2d4 d7d5 b1c3 g8f6",
        "e2e4 e7e6 d2d4 d7d5 e4e5 c7c5 c2c3",
        // Caro-Kann, Skandinávská, Pirc
        "e2e4 c7c6 d2d4 d7d5 b1c3 d5e4 c3e4 c8f5",
        "e2e4 d7d5 e4d5 d8d5 b1c3 d5a5 d2d4",
        "e2e4 d7d6 d2d4 g8f6 b1c3 g7g6",
        // Dámský gambit & Slovanská
        "d2d4 d7d5 c2c4 e7e6 b1c3 g8f6 c1g5",
        "d2d4 d7d5 c2c4 c7c6 g1f3 g8f6 b1c3 d5c4",
        "d2d4 d7d5 c2c4 d5c4 g1f3 g8f6",
        // Indické obrany
        "d2d4 g8f6 c2c4 g7g6 b1c3 f8g7 e2e4 d7d6",
        "d2d4 g8f6 c2c4 e7e6 b1c3 f8b4 e2e3",
        "d2d4 g8f6 c2c4 e7e6 g1f3 b7b6",
        // Londýn, Anglická, Réti
        "d2d4 d7d5 g1f3 g8f6 c1f4 c7c5 e2e3",
        "c2c4 e7e5 b1c3 g8f6 g1f3 b8c6",
      ];

      // Mapa zahajovací knihy: Zobrist klíč pozice -> pole doporučených UCI tahů
      const bookMap = new Map();

      function playUciMove(uci) {
        if (!uci || uci.length < 4) return false;
        const legal = generateLegalMovesList();
        for (let i = 0; i < legal.length; i++) {
          if (moveToUci(legal[i]) === uci) {
            makeMove(legal[i]);
            return true;
          }
        }
        return false;
      }

      function initBook() {
        for (let i = 0; i < BOOK_LINES.length; i++) {
          loadFen(START_FEN);
          const tokens = BOOK_LINES[i].split(" ");
          for (let j = 0; j < tokens.length; j++) {
            const uci = tokens[j];
            const key = hashHi + "_" + hashLo;
            let list = bookMap.get(key);
            if (!list) {
              list = [];
              bookMap.set(key, list);
            }
            if (!list.includes(uci)) list.push(uci);
            if (!playUciMove(uci)) break;
          }
        }
      }

      function lookupBook() {
        const list = bookMap.get(hashHi + "_" + hashLo);
        if (!list || list.length === 0) return null;
        return list[Math.floor(Math.random() * list.length)];
      }

      function getBookMoves() {
        const list = bookMap.get(hashHi + "_" + hashLo);
        return list ? list.slice() : [];
      }

      function extractPvUci() {
        const len = pvLen[0];
        const out = [];
        for (let i = 0; i < len; i++) {
          const m = pvTable[0][i];
          if (!m) break;
          out.push(moveToUci(m));
        }
        return out;
      }

      function searchMultiPv(rootMoves, targetDepth, onProgress) {
        const deadline = searchDeadline;
        searchDeadline = 0;
        let completedDepth = 0;
        let completedMoves = [];
        let previousBest = 0;

        try {
          for (let depth = 1; depth <= targetDepth; depth++) {
            activeIterDepth = depth;
            aborted = false;
            const orderedMoves = rootMoves.slice();
            const orderScores = new Int32Array(orderedMoves.length);
            scoreMoves(orderedMoves, orderScores, orderedMoves.length, previousBest, 0);

            const depthMoves = [];
            for (let i = 0; i < orderedMoves.length; i++) {
              if (depth > 1 && deadline > 0 && Date.now() >= deadline) {
                aborted = true;
                break;
              }

              pickMove(orderedMoves, orderScores, i, orderedMoves.length);
              const move = orderedMoves[i];
              const rootUci = moveToUci(move);
              const movingSide = side;
              makeMove(move);
              const score = -negamax(depth - 1, -INF, INF, 1, true, true);
              const pv = [rootUci];
              for (let j = 0; j < pvLen[1]; j++) {
                const childMove = pvTable[1][j];
                if (!childMove) break;
                pv.push(moveToUci(childMove));
              }
              undoMove();

              if (aborted) break;

              depthMoves.push({ uci: rootUci, score, pvUci: pv });
              const best = completedMoves[0];
              activeBestUci = best ? best.uci : rootUci;
              activeBestScoreWhite = best
                ? (movingSide === WHITE ? best.score : -best.score)
                : (movingSide === WHITE ? score : -score);
              activeBestPv = best ? best.pvUci : pv;

              if (onProgress) {
                const elapsedMs = Math.max(1, Date.now() - searchStart);
                onProgress({
                  depth: completedDepth,
                  searchingDepth: depth,
                  targetDepth,
                  bestMoveUci: activeBestUci,
                  scoreWhite: activeBestScoreWhite,
                  nodes,
                  nps: Math.round((nodes * 1000) / elapsedMs),
                  ttHitRate: ttProbes > 0 ? Math.round((ttHits * 100) / ttProbes) : 0,
                  elapsedMs,
                  pvUci: activeBestPv,
                  topMoves: completedMoves.slice(0, 3).map((candidate) => ({
                    uci: candidate.uci,
                    scoreWhite: movingSide === WHITE ? candidate.score : -candidate.score,
                    pvUci: candidate.pvUci,
                  })),
                  currentRootMoveUci: rootUci,
                  currentRootIndex: i + 1,
                  rootMoveCount: orderedMoves.length,
                });
              }
            }

            if (aborted || depthMoves.length !== rootMoves.length) break;

            completedMoves = depthMoves.sort((a, b) => b.score - a.score);
            completedDepth = depth;
            previousBest = rootMoves.find((move) => moveToUci(move) === completedMoves[0].uci) || rootMoves[0];
            activeDoneDepth = depth;
            activeBestUci = completedMoves[0].uci;
            activeBestScoreWhite = side === WHITE
              ? completedMoves[0].score
              : -completedMoves[0].score;
            activeBestPv = completedMoves[0].pvUci;

            if (onProgress) {
              const elapsedMs = Math.max(1, Date.now() - searchStart);
              onProgress({
                depth,
                searchingDepth: depth,
                targetDepth,
                bestMoveUci: activeBestUci,
                scoreWhite: activeBestScoreWhite,
                nodes,
                nps: Math.round((nodes * 1000) / elapsedMs),
                ttHitRate: ttProbes > 0 ? Math.round((ttHits * 100) / ttProbes) : 0,
                elapsedMs,
                pvUci: activeBestPv,
                topMoves: completedMoves.slice(0, 3).map((candidate) => ({
                  uci: candidate.uci,
                  scoreWhite: side === WHITE ? candidate.score : -candidate.score,
                  pvUci: candidate.pvUci,
                })),
                currentRootIndex: orderedMoves.length,
                rootMoveCount: orderedMoves.length,
              });
            }
          }
        } finally {
          searchDeadline = deadline;
          activeOnProgress = null;
        }

        const elapsedMs = Math.max(1, Date.now() - searchStart);
        const best = completedMoves[0];
        const topMoves = completedMoves.slice(0, 3).map((candidate) => ({
          uci: candidate.uci,
          scoreWhite: side === WHITE ? candidate.score : -candidate.score,
          pvUci: candidate.pvUci,
        }));
        return {
          bestMoveUci: best ? best.uci : null,
          topMoves,
          scoreWhite: best ? (side === WHITE ? best.score : -best.score) : evaluate(),
          scoreSide: best ? best.score : evaluate(),
          depth: completedDepth,
          targetDepth,
          nodes,
          nps: Math.round((nodes * 1000) / elapsedMs),
          ttHitRate: ttProbes > 0 ? Math.round((ttHits * 100) / ttProbes) : 0,
          elapsedMs,
          pvUci: best ? best.pvUci : [],
          fromBook: false,
          isRandom: false,
        };
      }

      // Hlavní iterativní prohlubování (hloubka 0 až 20)
      function search(opts) {
        const parsedDepth = parseInt(opts.depth, 10);
        const selectedDepth = Number.isNaN(parsedDepth) ? 5 : Math.max(0, Math.min(20, parsedDepth));
        const targetDepth = selectedDepth;
        const timeLimitMs = opts.timeLimitMs || 0;
        const useBook = Boolean(opts.useBook);
        const onProgress = opts.onProgress || null;
        learnerMode = targetDepth === 23;
        drawMode = selectedDepth === 24;
        predictedHumanMoves = learnerMode && Array.isArray(opts.predictedHumanMoves)
          ? opts.predictedHumanMoves.slice(0, 5)
          : [];

        // Kontrola zahajovací knihy před startem výpočtu (pro hloubku >= 1)
        if (useBook && targetDepth > 0) {
          const bookUci = lookupBook();
          if (bookUci) {
            return {
              bestMoveUci: bookUci,
              topMoves: [{ uci: bookUci, scoreWhite: side === WHITE ? 10 : -10 }],
              scoreWhite: side === WHITE ? 10 : -10,
              scoreSide: 10,
              depth: 0,
              targetDepth,
              nodes: 1,
              nps: 0,
              ttHitRate: 0,
              elapsedMs: 1,
              pvUci: [bookUci],
              fromBook: true,
              isRandom: false,
            };
          }
        }

        const rootMoves = generateLegalMovesList();
        if (rootMoves.length === 0) {
          return {
            bestMoveUci: null,
            topMoves: [],
            scoreWhite: isInCheck(side) ? (side === WHITE ? -MATE_SCORE : MATE_SCORE) : 0,
            scoreSide: isInCheck(side) ? -MATE_SCORE : 0,
            depth: 0,
            targetDepth,
            nodes: 0,
            nps: 0,
            ttHitRate: 0,
            elapsedMs: 0,
            pvUci: [],
            fromBook: false,
            isRandom: false,
          };
        }

        // Hloubka 0: čistě náhodný legální tah bez vyhledávání a bez knihy
        if (targetDepth === 0) {
          const picked = rootMoves[Math.floor(Math.random() * rootMoves.length)];
          makeMove(picked);
          const evAfter = -evaluate();
          undoMove();
          const uci = moveToUci(picked);
          return {
            bestMoveUci: uci,
            topMoves: [{ uci, scoreWhite: side === WHITE ? evAfter : -evAfter }],
            scoreWhite: side === WHITE ? evAfter : -evAfter,
            scoreSide: evAfter,
            depth: 0,
            targetDepth: 0,
            nodes: rootMoves.length,
            nps: 0,
            ttHitRate: 0,
            elapsedMs: 1,
            pvUci: [uci],
            fromBook: false,
            isRandom: true,
          };
        }

        if (rootMoves.length === 1) {
          const only = moveToUci(rootMoves[0]);
          const ev = evaluate();
          return {
            bestMoveUci: only,
            topMoves: [{ uci: only, scoreWhite: side === WHITE ? ev : -ev, pvUci: [only] }],
            scoreWhite: side === WHITE ? ev : -ev,
            scoreSide: ev,
            depth: 1,
            targetDepth,
            nodes: 1,
            nps: 0,
            ttHitRate: 0,
            elapsedMs: 1,
            pvUci: [only],
            fromBook: false,
            isRandom: false,
          };
        }

        // Příprava struktur pro nový výpočet
        searchGen = (searchGen + 1) & 0xff;
        nodes = 0;
        ttProbes = 0;
        ttHits = 0;
        aborted = false;
        trickyMode = targetDepth === 21;
        rageMode = targetDepth === 22;
        searchStart = Date.now();
        searchDeadline = timeLimitMs > 0 ? searchStart + timeLimitMs : 0;
        killers.fill(0);
        for (let i = 0; i < historyHeur.length; i++) {
          historyHeur[i] >>= 1;
        }

        let bestMove = rootMoves[0];
        let bestScore = evaluate();
        let bestPv = [moveToUci(bestMove)];
        let completedDepth = 0;
        let completedRootScores = [];

        activeOnProgress = onProgress;
        activeTargetDepth = targetDepth;
        activeIterDepth = 0;
        activeDoneDepth = 0;
        activeBestUci = moveToUci(bestMove);
        activeBestScoreWhite = side === WHITE ? bestScore : -bestScore;
        activeBestPv = bestPv;
        lastProgressMs = searchStart;

        if (opts.multiPv) {
          return searchMultiPv(rootMoves, targetDepth, onProgress);
        }

        try {
          // Iterativní prohlubování od 1 po targetDepth
          for (let d = 1; d <= targetDepth; d++) {
            activeIterDepth = d;
            let alpha = -INF;
            let beta = INF;
            let delta = 45;

            // Aspirační okna od hloubky 4 pro rychlejší prořezávání
            if (d >= 4 && Math.abs(bestScore) < MATE_THRESHOLD) {
              alpha = bestScore - delta;
              beta = bestScore + delta;
            }

            let depthBestMove = bestMove;
            let depthBestScore = -INF;
            let depthPv = bestPv;
            let failed = true;
            let depthRootScores = [];

            while (failed) {
              failed = false;
              depthRootScores = [];
              const rMoves = moveBuf[0];
              const rScores = scoreBuf[0];
              for (let i = 0; i < rootMoves.length; i++) {
                rMoves[i] = rootMoves[i];
              }
              scoreMoves(rMoves, rScores, rootMoves.length, bestMove, 0);

              let localAlpha = alpha;
              let localBestMove = rMoves[0];
              let localBestScore = -INF;
              let trickyMove = 0;
              let trickyScore = -INF;
              let trickyBonus = 0;
              let rageCaptureMove = 0;
              let rageCaptureValue = -1;
              let rageCaptureScore = -INF;
              let learnerMove = 0;
              let learnerScore = -INF;
              let rageMateMove = 0;
              let drawMove = 0;
              let drawScore = INF;
              let drawNeutralMove = 0;
              let drawNeutralScore = INF;
              pvLen[0] = 0;

              for (let i = 0; i < rootMoves.length; i++) {
                pickMove(rMoves, rScores, i, rootMoves.length);
                const m = rMoves[i];

                makeMove(m);
                let drawMateMove = false;
                let drawTerminalMove = false;
                if (drawMode) {
                  const terminal = getGameStatus();
                  drawMateMove = terminal.state === "checkmate";
                  drawTerminalMove = terminal.winner === null && terminal.state !== "ongoing";
                }
                let score;
                let moveBonus = 0;
                if (learnerMode && predictedHumanMoves.length > 0) {
                  const replies = generateLegalMovesList();
                  for (let r = 0; r < replies.length; r++) {
                    const replyUci = moveToUci(replies[r]);
                    const predictionIndex = predictedHumanMoves.indexOf(replyUci);
                    if (predictionIndex >= 0) {
                      moveBonus += 260 - predictionIndex * 40;
                      break;
                    }
                  }
                }
                if (rageMode) {
                  if (mCap(m) !== 0) {
                    rageCaptureValue = Math.max(rageCaptureValue, MG_VAL[mCap(m) & 7] || 0);
                  }
                  if (mPromo(m) !== 0) moveBonus += 500;
                  if (isInCheck(side)) moveBonus += 350;
                }
                if (trickyMode) {
                  if (mPromo(m) !== 0) moveBonus += 180;
                  if (isInCheck(side)) moveBonus += 150;
                  // Pohled po tahu: pokud soupeř legálně může sebrat právě
                  // posunutou figuru, která má větší cenu, jedná se o
                  // skutečnou materiální oběť/gambit. Tato bonusová cesta
                  // umožňuje engine prohlédnout i variantu, kde nabídnutá
                  // figura stojí pozici a iniciativu.
                  if (mMoved(m) !== PAWN || mPromo(m) !== 0) {
                    const movedValue = MG_VAL[mMoved(m) & 7] || 0;
                    const responses = generateLegalMovesList();
                    for (let r = 0; r < responses.length; r++) {
                      const rm = responses[r];
                      if (mTo(rm) === mTo(m) && mCap(rm) !== 0) {
                        const captureValue = MG_VAL[mMoved(rm) & 7] || 0;
                        if (movedValue > captureValue) {
                          moveBonus += Math.min(320, Math.max(140, (movedValue - captureValue) / 2));
                        }
                        break;
                      }
                    }
                  }
                }
                if (i === 0) {
                  score = -negamax(d - 1, -beta, -localAlpha, 1, true, true);
                } else {
                  score = -negamax(d - 1, -localAlpha - 1, -localAlpha, 1, true, false);
                  if (!aborted && score > localAlpha && score < beta) {
                    score = -negamax(d - 1, -beta, -localAlpha, 1, true, true);
                  }
                }
                undoMove();

                if (aborted) break;

                if (drawMode) {
                  if (drawMateMove) {
                    score = -INF;
                  } else {
                    const neutralDistance = Math.abs(score);
                    if (neutralDistance < drawNeutralScore) {
                      drawNeutralScore = neutralDistance;
                      drawNeutralMove = m;
                    }
                    if (drawTerminalMove && neutralDistance < drawScore) {
                      drawScore = neutralDistance;
                      drawMove = m;
                    }
                  }
                }

                depthRootScores.push({ uci: moveToUci(m), score });

                if (learnerMode && moveBonus > 0 && score > learnerScore) {
                  learnerScore = score;
                  learnerMove = m;
                }

                if (rageMode) {
                  if (score >= MATE_THRESHOLD) rageMateMove = m;
                  if (mCap(m) !== 0) {
                    const victimValue = MG_VAL[mCap(m) & 7] || 0;
                    if (victimValue > rageCaptureValue) {
                      rageCaptureValue = victimValue;
                      rageCaptureMove = m;
                      rageCaptureScore = score;
                    } else if (victimValue === rageCaptureValue && score > rageCaptureScore) {
                      rageCaptureMove = m;
                      rageCaptureScore = score;
                    }
                  }
                }

                if (trickyMode && moveBonus > 0 && score > trickyScore) {
                  trickyScore = score;
                  trickyMove = m;
                  trickyBonus = moveBonus;
                }

                if (score > localBestScore) {
                  localBestScore = score;
                  localBestMove = m;
                  if (score > localAlpha) {
                    localAlpha = score;
                    pvTable[0][0] = m;
                    const childLen = pvLen[1];
                    for (let j = 0; j < childLen; j++) {
                      pvTable[0][j + 1] = pvTable[1][j];
                    }
                    pvLen[0] = childLen + 1;
                    // Průběžný nejlepší tah aktualizujeme pouze při reálném vylepšení alfy
                    activeBestUci = moveToUci(localBestMove);
                    activeBestScoreWhite = side === WHITE ? localBestScore : -localBestScore;
                    if (pvLen[0] > 0) activeBestPv = extractPvUci();
                  }
                }

                if (onProgress && d >= 6 && (i === 0 || (i & 3) === 0 || score >= localAlpha)) {
                  const now = Date.now();
                  lastProgressMs = now;
                  const elapsed = Math.max(1, now - searchStart);
                  onProgress({
                    depth: completedDepth,
                    searchingDepth: d,
                    targetDepth,
                    bestMoveUci: activeBestUci,
                    scoreWhite: activeBestScoreWhite,
                    nodes,
                    nps: Math.round((nodes * 1000) / elapsed),
                    ttHitRate: ttProbes > 0 ? Math.round((ttHits * 100) / ttProbes) : 0,
                    elapsedMs: elapsed,
                    pvUci: activeBestPv,
                  });
                }

                if (localAlpha >= beta) break;
              }

              if (aborted) break;

              if (rageMode) {
                if (rageMateMove) {
                  localBestMove = rageMateMove;
                  localBestScore = MATE_SCORE;
                  pvLen[0] = 1;
                  pvTable[0][0] = rageMateMove;
                } else if (rageCaptureMove && rageCaptureScore >= localBestScore - 1200) {
                  localBestMove = rageCaptureMove;
                  localBestScore = rageCaptureScore;
                  pvLen[0] = 1;
                  pvTable[0][0] = rageCaptureMove;
                }
              }

              if (learnerMode && learnerMove && learnerScore >= localBestScore - 500) {
                localBestMove = learnerMove;
                localBestScore = learnerScore;
                pvLen[0] = 1;
                pvTable[0][0] = learnerMove;
              }

              // Režim !? Tricky: drží prohledávání agresivní, ale nezaměňuje
              // riskantní tah za jasně prohraný. Vybere ho jen v rozumném
              // ztrátovém pásmu, kde může úspěšný gambit vydělat.
              if (trickyMode && trickyMove && trickyScore >= localBestScore - 500) {
                const riskyAdjusted = trickyScore + trickyBonus;
                const normalAdjusted = localBestScore + 80;
                if (riskyAdjusted >= normalAdjusted) {
                  localBestMove = trickyMove;
                  localBestScore = trickyScore;
                  pvLen[0] = 1;
                  pvTable[0][0] = trickyMove;
                }
              }

              if (drawMode) {
                const selectedDrawMove = drawMove || drawNeutralMove;
                if (selectedDrawMove) {
                  localBestMove = selectedDrawMove;
                  localBestScore = drawMove ? 0 : -drawNeutralScore;
                  pvLen[0] = 1;
                  pvTable[0][0] = selectedDrawMove;
                }
              }

              if (localBestScore <= alpha && alpha > -INF) {
                alpha = delta >= 400 ? -INF : Math.max(-INF, alpha - delta);
                delta *= 3;
                failed = true;
              } else if (localBestScore >= beta && beta < INF) {
                beta = delta >= 400 ? INF : Math.min(INF, beta + delta);
                delta *= 3;
                failed = true;
              } else {
                depthBestMove = localBestMove;
                depthBestScore = localBestScore;
                depthPv = pvLen[0] > 0 ? extractPvUci() : [moveToUci(localBestMove)];
              }
            }

            if (aborted) break;

            bestMove = depthBestMove;
            bestScore = depthBestScore;
            bestPv = depthPv;
            completedDepth = d;
            completedRootScores = depthRootScores;
            activeDoneDepth = d;
            activeBestUci = moveToUci(bestMove);
            activeBestScoreWhite = side === WHITE ? bestScore : -bestScore;
            activeBestPv = bestPv;
            storeTT(d, bestScore, TT_EXACT, bestMove, 0);

            const now = Date.now();
            lastProgressMs = now;
            const elapsed = Math.max(1, now - searchStart);
            if (onProgress) {
              onProgress({
                depth: completedDepth,
                searchingDepth: d,
                targetDepth,
                bestMoveUci: activeBestUci,
                scoreWhite: activeBestScoreWhite,
                nodes,
                nps: Math.round((nodes * 1000) / elapsed),
                ttHitRate: ttProbes > 0 ? Math.round((ttHits * 100) / ttProbes) : 0,
                elapsedMs: elapsed,
                pvUci: activeBestPv,
              });
            }

            // Pokud už byl nalezen vynucený mat v rámci dokončené hloubky, není nutné počítat dál
            if (Math.abs(bestScore) >= MATE_THRESHOLD) {
              const matePlies = MATE_SCORE - Math.abs(bestScore);
              if (matePlies <= d) break;
            }
          }
        } finally {
          activeOnProgress = null;
        }

        const totalMs = Math.max(1, Date.now() - searchStart);
        return {
          bestMoveUci: moveToUci(bestMove),
          topMoves: completedRootScores
            .sort((a, b) => b.score - a.score)
            .slice(0, 3)
            .map(({ uci, score }) => ({
              uci,
              scoreWhite: side === WHITE ? score : -score,
            })),
          scoreWhite: side === WHITE ? bestScore : -bestScore,
          scoreSide: bestScore,
          depth: completedDepth || 1,
          targetDepth,
          nodes,
          nps: Math.round((nodes * 1000) / totalMs),
          ttHitRate: ttProbes > 0 ? Math.round((ttHits * 100) / ttProbes) : 0,
          elapsedMs: totalMs,
          pvUci: bestPv,
          fromBook: false,
          isRandom: false,
        };
      }

      // Pomocný převod tahu do standardní šachové notace (SAN s figurkami)
      function moveToSan(m, useFigurines) {
        if (!m) return "";
        const figMap = useFigurines
          ? { 2: "♘", 3: "♗", 4: "♖", 5: "♕", 6: "♔" }
          : { 2: "N", 3: "B", 4: "R", 5: "Q", 6: "K" };

        const from = mFrom(m);
        const to = mTo(m);
        const moved = mMoved(m);
        const pt = moved & 7;
        const cap = mCap(m);
        const promo = mPromo(m);

        let san = "";
        if (m & FLAG_CASTLE) {
          san = to > from ? "O-O" : "O-O-O";
        } else if (pt === PAWN) {
          if (cap) san += FILES[fileOf(from)] + "x";
          san += sqToUci(to);
          if (promo) san += "=" + figMap[promo];
        } else {
          san += figMap[pt];
          // Jednoznačné rozlišení při více figurkách stejného typu mířících na stejné pole
          const legal = generateLegalMovesList();
          let sameFile = false;
          let sameRank = false;
          let ambiguous = false;
          for (let i = 0; i < legal.length; i++) {
            const lm = legal[i];
            if (lm === m) continue;
            if (mMoved(lm) === moved && mTo(lm) === to) {
              ambiguous = true;
              if (fileOf(mFrom(lm)) === fileOf(from)) sameFile = true;
              if (rankOf(mFrom(lm)) === rankOf(from)) sameRank = true;
            }
          }
          if (ambiguous) {
            if (!sameFile) san += FILES[fileOf(from)];
            else if (!sameRank) san += (8 - rankOf(from));
            else san += sqToUci(from);
          }
          if (cap) san += "x";
          san += sqToUci(to);
        }

        // Přípona pro šach / šachmat
        makeMove(m);
        if (isInCheck(side)) {
          const replies = generateLegalMovesList();
          san += replies.length === 0 ? "#" : "+";
        }
        undoMove();
        return san;
      }

      // Inicializace zahajovací knihy a základní pozice
      initBook();
      loadFen(START_FEN);

      return {
        START_FEN,
        EMPTY, PAWN, KNIGHT, BISHOP, ROOK, QUEEN, KING, WHITE, BLACK,
        FLAG_EP, FLAG_CASTLE, FLAG_PAWN_DOUBLE,
        sq0x88, rankOf, fileOf, sqToUci, uciToSq, moveToUci,
        mFrom, mTo, mMoved, mCap, mPromo,
        loadFen, getFen, clearTT,
        getBoard: () => board,
        getPieceAt: (r, c) => board[sq0x88(r, c)],
        getSide: () => (side === WHITE ? "w" : "b"),
        getFullmove: () => fullmoveNumber,
        getKingSq: (color) => (color === "w" ? kingSqW : kingSqB),
        isInCheck: (color) => isInCheck(color === "w" ? WHITE : BLACK),
        getBookMoves,
        makeMove, undoMove, playUciMove,
        generateLegalMovesList,
        getGameStatus,
        evaluate,
        search,
        moveToSan,
        MATE_SCORE,
        MATE_THRESHOLD,
      };
    }

    /* Vstupní funkce pro Web Worker (zkompilována přes Blob URL) */
    function workerEntry() {
      const engine = createChessEngine();
      self.onmessage = function (ev) {
        const msg = ev.data;
        if (!msg) return;
        if (msg.type === "clearTT") {
          engine.clearTT();
          return;
        }
        if (msg.type === "search") {
          try {
            engine.loadFen(msg.startFen || engine.START_FEN);
            if (Array.isArray(msg.movesUci)) {
              for (let i = 0; i < msg.movesUci.length; i++) {
                engine.playUciMove(msg.movesUci[i]);
              }
            }
            const result = engine.search({
              depth: msg.depth,
              timeLimitMs: msg.timeLimitMs,
              useBook: msg.useBook,
              multiPv: msg.multiPv,
              predictedHumanMoves: msg.predictedHumanMoves || [],
              onProgress: function (p) {
                self.postMessage({
                  type: "progress",
                  reqId: msg.reqId,
                  purpose: msg.purpose || "move",
                  data: p,
                });
              },
            });
            self.postMessage({
              type: "done",
              reqId: msg.reqId,
              purpose: msg.purpose || "move",
              data: result,
            });
          } catch (err) {
            self.postMessage({
              type: "error",
              reqId: msg.reqId,
              purpose: msg.purpose || "move",
              error: String(err),
            });
          }
          return;
        }
        // Vyhodnocení jedné pozice pro zpětnou analýzu partie
        if (msg.type === "analyzePos") {
          try {
            engine.loadFen(msg.startFen || engine.START_FEN);
            if (Array.isArray(msg.movesUci)) {
              for (let i = 0; i < msg.movesUci.length; i++) {
                engine.playUciMove(msg.movesUci[i]);
              }
            }
            const status = engine.getGameStatus();
            const bookMoves = engine.getBookMoves();
            const side = engine.getSide();

            if (status.state !== "ongoing") {
              const terminalScore =
                status.state === "checkmate"
                  ? (status.winner === "w" ? engine.MATE_SCORE : -engine.MATE_SCORE)
                  : 0;
              self.postMessage({
                type: "analyzeDone",
                reqId: msg.reqId,
                index: msg.index,
                data: {
                  side,
                  status: status.state,
                  winner: status.winner,
                  scoreWhite: terminalScore,
                  bestMoveUci: null,
                  pvUci: [],
                  depth: msg.depth,
                  bookMoves,
                },
              });
              return;
            }

            const result = engine.search({
              depth: msg.depth,
              timeLimitMs: msg.timeLimitMs || 2000,
              useBook: false,
            });

            self.postMessage({
              type: "analyzeDone",
              reqId: msg.reqId,
              index: msg.index,
              data: {
                side,
                status: status.state,
                winner: status.winner,
                scoreWhite: result.scoreWhite,
                bestMoveUci: result.bestMoveUci,
                pvUci: result.pvUci || [],
                depth: result.depth,
                bookMoves,
              },
            });
          } catch (err) {
            self.postMessage({
              type: "analyzeError",
              reqId: msg.reqId,
              index: msg.index,
              error: String(err),
            });
          }
        }
      };
    }

    /* =========================================================================
       2. VEKTOROVÉ SVG FIGURKY (Staunton styl, bez externích obrázků)
       ========================================================================= */
    const PIECE_SVGS = {
      wK: `<svg viewBox="0 0 45 45"><g fill="none" fill-rule="evenodd" stroke="#181614" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"><path d="M22.5 11.63V6M20 8h5" stroke-linejoin="miter"/><path d="M22.5 25s4.5-7.5 3-10.5c0 0-1-2.5-3-2.5s-3 2.5-3 2.5c-1.5 3 3 10.5 3 10.5" fill="#fbf8f1" stroke-linecap="butt" stroke-linejoin="miter"/><path d="M11.5 37c5.5 3.5 15.5 3.5 21 0v-7s9-4.5 6-10.5c-4-6.5-13.5-3.5-16 4V27v-3.5c-3.5-7.5-13-10.5-16-4-3 6 5 10 5 10V37z" fill="#fbf8f1"/><path d="M11.5 30c5.5-3 15.5-3 21 0M11.5 33.5c5.5-3 15.5-3 21 0M11.5 37c5.5-3 15.5-3 21 0"/></g></svg>`,
      wQ: `<svg viewBox="0 0 45 45"><g fill="#fbf8f1" fill-rule="evenodd" stroke="#181614" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"><path d="M8 12a2 2 0 1 1-4 0 2 2 0 1 1 4 0zM24.5 7.5a2 2 0 1 1-4 0 2 2 0 1 1 4 0zM41 12a2 2 0 1 1-4 0 2 2 0 1 1 4 0zM16 8.5a2 2 0 1 1-4 0 2 2 0 1 1 4 0zM33 9a2 2 0 1 1-4 0 2 2 0 1 1 4 0z"/><path d="M9 26c8.5-1.5 21-1.5 27 0l2-12-7 11V11l-5.5 13.5-3-15-3 15-5.5-14V25L7 14l2 12z" stroke-linecap="butt"/><path d="M9 26c0 2 1.5 2 2.5 4 1 1.5 1 1 .5 3.5-1.5 1-1.5 2.5-1.5 2.5-1.5 1.5.5 2.5.5 2.5 6.5 1 16.5 1 23 0 0 0 1.5-1 0-2.5 0 0 .5-1.5-1-2.5-.5-2.5-.5-2 .5-3.5 1-2 2.5-2 2.5-4-8.5-1.5-18.5-1.5-27 0z"/><path d="M11.5 30c3.5-1 18.5-1 22 0M12 33.5c6-1 15-1 21 0" fill="none"/></g></svg>`,
      wR: `<svg viewBox="0 0 45 45"><g fill="#fbf8f1" fill-rule="evenodd" stroke="#181614" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"><path d="M9 39h27v-3H9v3zM12 36v-4h21v4H12zM11 14V9h4v2h5V9h5v2h5V9h4v5" stroke-linecap="butt"/><path d="M34 14l-3 3H14l-3-3"/><path d="M31 17v12.5H14V17" stroke-linecap="butt" stroke-linejoin="miter"/><path d="M31 29.5l1.5 2.5h-20l1.5-2.5"/><path d="M11 14h23" fill="none" stroke-linejoin="miter"/></g></svg>`,
      wB: `<svg viewBox="0 0 45 45"><g fill="none" fill-rule="evenodd" stroke="#181614" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"><g fill="#fbf8f1" stroke-linecap="butt"><path d="M9 36c3.39-.97 10.11.43 13.5-2 3.39 2.43 10.11 1.03 13.5 2 0 0 1.65.54 3 2-.68.97-1.65.99-3 .5-3.39-.97-10.11.46-13.5-1-3.39 1.46-10.11.03-13.5 1-1.354.49-2.323.47-3-.5 1.354-1.94 3-2 3-2z"/><path d="M15 32c2.5 2.5 12.5 2.5 15 0 .5-1.5 0-2 0-2 0-2.5-2.5-4-2.5-4 5.5-1.5 6-11.5-5-15.5-11 4-10.5 14-5 15.5 0 0-2.5 1.5-2.5 4 0 0-.5.5 0 2z"/><path d="M25 8a2.5 2.5 0 1 1-5 0 2.5 2.5 0 1 1 5 0z"/></g><path d="M17.5 26h10M15 30h15m-7.5-14.5v5M20 18h5" stroke-linejoin="miter"/></g></svg>`,
      wN: `<svg viewBox="0 0 45 45"><g fill="none" fill-rule="evenodd" stroke="#181614" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"><path d="M22 10c10.5 1 16.5 8 16 29H15c0-9 10-6.5 8-21" fill="#fbf8f1"/><path d="M24 18c.38 2.91-5.55 7.37-8 9-3 2-2.82 4.34-5 4-1.042-.94 1.41-3.04 0-3-1 0 .19 1.23-1 2-1 0-4.003 1-4-4 0-2 6-12 6-12s1.89-1.9 2-3.5c-.73-.994-.5-2-.5-3 1-1 3 2.5 3 2.5h2s.78-1.992 2.5-3c1 0 1 3 1 3" fill="#fbf8f1"/><path d="M9.5 25.5a.5.5 0 1 1-1 0 .5.5 0 1 1 1 0zM14.933 15.75a.5 1.5 30 1 1-.866-.5.5 1.5 30 1 1 .866.5z" fill="#181614"/></g></svg>`,
      wP: `<svg viewBox="0 0 45 45"><path d="M22.5 9c-2.21 0-4 1.79-4 4 0 .89.29 1.71.78 2.38C17.33 16.5 16 18.59 16 21c0 2.03.94 3.84 2.41 5.03-3 1.06-7.41 5.55-7.41 13.47h23c0-7.92-4.41-12.41-7.41-13.47 1.47-1.19 2.41-3 2.41-5.03 0-2.41-1.33-4.5-3.28-5.62.49-.67.78-1.49.78-2.38 0-2.21-1.79-4-4-4z" fill="#fbf8f1" stroke="#181614" stroke-width="1.5" stroke-linecap="round"/></svg>`,
      bK: `<svg viewBox="0 0 45 45"><g fill="none" fill-rule="evenodd" stroke="#12100e" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"><path d="M22.5 11.63V6" stroke-linejoin="miter"/><path d="M22.5 25s4.5-7.5 3-10.5c0 0-1-2.5-3-2.5s-3 2.5-3 2.5c-1.5 3 3 10.5 3 10.5" fill="#231f1c" stroke-linecap="butt" stroke-linejoin="miter"/><path d="M11.5 37c5.5 3.5 15.5 3.5 21 0v-7s9-4.5 6-10.5c-4-6.5-13.5-3.5-16 4V27v-3.5c-3.5-7.5-13-10.5-16-4-3 6 5 10 5 10V37z" fill="#231f1c"/><path d="M20 8h5" stroke-linejoin="miter"/><path d="M32 29.5s8.5-4 6.03-9.65C34.15 14 25 18 22.5 24.5v2.1-2.1C20 18 9.906 14 6.997 19.85c-2.497 5.65 4.853 9 4.853 9" stroke="#ece5d8"/><path d="M11.5 30c5.5-3 15.5-3 21 0M11.5 33.5c5.5-3 15.5-3 21 0M11.5 37c5.5-3 15.5-3 21 0" stroke="#ece5d8"/></g></svg>`,
      bQ: `<svg viewBox="0 0 45 45"><g fill-rule="evenodd" stroke="#12100e" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"><g fill="#231f1c"><circle cx="6" cy="12" r="2.75"/><circle cx="14" cy="9" r="2.75"/><circle cx="22.5" cy="8" r="2.75"/><circle cx="31" cy="9" r="2.75"/><circle cx="39" cy="12" r="2.75"/></g><path d="M9 26c8.5-1.5 21-1.5 27 0l2.5-12.5L31 25l-.3-14.1-5.2 13.6-3-14.5-3 14.5-5.2-13.6L14 25 6.5 13.5 9 26z" fill="#231f1c" stroke-linecap="butt"/><path d="M9 26c0 2 1.5 2 2.5 4 1 1.5 1 1 .5 3.5-1.5 1-1.5 2.5-1.5 2.5-1.5 1.5.5 2.5.5 2.5 6.5 1 16.5 1 23 0 0 0 1.5-1 0-2.5 0 0 .5-1.5-1-2.5-.5-2.5-.5-2 .5-3.5 1-2 2.5-2 2.5-4-8.5-1.5-18.5-1.5-27 0z" fill="#231f1c" stroke-linecap="butt"/><path d="M11 38.5a35 35 1 0 0 23 0" fill="none" stroke-linecap="butt"/><path d="M11 29a35 35 1 0 1 23 0M12.5 31.5h20M11.5 34.5a35 35 1 0 0 22 0M10.5 37.5a35 35 1 0 0 24 0" fill="none" stroke="#ece5d8"/></g></svg>`,
      bR: `<svg viewBox="0 0 45 45"><g fill-rule="evenodd" stroke="#12100e" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"><path d="M9 39h27v-3H9v3zM12.5 32l1.5-2.5h17l1.5 2.5h-20zM12 36v-4h21v4H12z" fill="#231f1c" stroke-linecap="butt"/><path d="M14 29.5v-13h17v13H14z" fill="#231f1c" stroke-linecap="butt" stroke-linejoin="miter"/><path d="M14 16.5L11 14h23l-3 2.5H14zM11 14V9h4v2h5V9h5v2h5V9h4v5H11z" fill="#231f1c" stroke-linecap="butt"/><path d="M12 35.5h21M13 31.5h19M14 29.5h17M14 16.5h17M11 14h23" fill="none" stroke="#ece5d8" stroke-width="1" stroke-linejoin="miter"/></g></svg>`,
      bB: `<svg viewBox="0 0 45 45"><g fill="none" fill-rule="evenodd" stroke="#12100e" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"><g fill="#231f1c" stroke-linecap="butt"><path d="M9 36c3.39-.97 10.11.43 13.5-2 3.39 2.43 10.11 1.03 13.5 2 0 0 1.65.54 3 2-.68.97-1.65.99-3 .5-3.39-.97-10.11.46-13.5-1-3.39 1.46-10.11.03-13.5 1-1.354.49-2.323.47-3-.5 1.354-1.94 3-2 3-2z"/><path d="M15 32c2.5 2.5 12.5 2.5 15 0 .5-1.5 0-2 0-2 0-2.5-2.5-4-2.5-4 5.5-1.5 6-11.5-5-15.5-11 4-10.5 14-5 15.5 0 0-2.5 1.5-2.5 4 0 0-.5.5 0 2z"/><path d="M25 8a2.5 2.5 0 1 1-5 0 2.5 2.5 0 1 1 5 0z"/></g><path d="M17.5 26h10M15 30h15m-7.5-14.5v5M20 18h5" stroke="#ece5d8" stroke-linejoin="miter"/></g></svg>`,
      bN: `<svg viewBox="0 0 45 45"><g fill="none" fill-rule="evenodd" stroke="#12100e" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"><path d="M22 10c10.5 1 16.5 8 16 29H15c0-9 10-6.5 8-21" fill="#231f1c"/><path d="M24 18c.38 2.91-5.55 7.37-8 9-3 2-2.82 4.34-5 4-1.042-.94 1.41-3.04 0-3-1 0 .19 1.23-1 2-1 0-4.003 1-4-4 0-2 6-12 6-12s1.89-1.9 2-3.5c-.73-.994-.5-2-.5-3 1-1 3 2.5 3 2.5h2s.78-1.992 2.5-3c1 0 1 3 1 3" fill="#231f1c"/><path d="M9.5 25.5a.5.5 0 1 1-1 0 .5.5 0 1 1 1 0zM14.933 15.75a.5 1.5 30 1 1-.866-.5.5 1.5 30 1 1 .866.5z" fill="#ece5d8" stroke="#ece5d8"/><path d="M24.55 10.4l-.45 1.45.5.15c3.15 1 5.65 2.49 7.9 6.75S35.75 29.06 35.25 39l-.05.5h2.25l.05-.5c.5-10.06-.88-16.85-3.25-21.34-2.37-4.49-5.79-6.64-9.19-7.16l-.51-.1z" fill="#ece5d8" stroke="none"/></g></svg>`,
      bP: `<svg viewBox="0 0 45 45"><path d="M22.5 9c-2.21 0-4 1.79-4 4 0 .89.29 1.71.78 2.38C17.33 16.5 16 18.59 16 21c0 2.03.94 3.84 2.41 5.03-3 1.06-7.41 5.55-7.41 13.47h23c0-7.92-4.41-12.41-7.41-13.47 1.47-1.19 2.41-3 2.41-5.03 0-2.41-1.33-4.5-3.28-5.62.49-.67.78-1.49.78-2.38 0-2.21-1.79-4-4-4z" fill="#231f1c" stroke="#12100e" stroke-width="1.5" stroke-linecap="round"/></svg>`,
    };

    const CODE_TO_KEY = {
      1: "wP", 2: "wN", 3: "wB", 4: "wR", 5: "wQ", 6: "wK",
      9: "bP", 10: "bN", 11: "bB", 12: "bR", 13: "bQ", 14: "bK",
    };

    const DEPTH_META = {
      0: { label: "Náhodný (0)", hint: "0 půltahů dopředu: vybírá čistě náhodný legální tah (ignoruje zahajovací knihu).", tier: "zero" },
      1: { label: "Začátečník", hint: "Okamžitá reakce (1 půltah), dělá taktické chyby.", tier: "normal" },
      2: { label: "Příležitostný", hint: "Vidí základní braní a jednoduché hrozby.", tier: "normal" },
      3: { label: "Klubový I", hint: "Solidní rekreační úroveň, odpovídá okamžitě.", tier: "normal" },
      4: { label: "Klubový II", hint: "Dobrá kombinatorika, obvykle do 0,2 s.", tier: "normal" },
      5: { label: "Pokročilý", hint: "", tier: "normal" },
      6: { label: "Silný", hint: "Silné taktické i poziční chápání (typicky 0,3–1,5 s).", tier: "normal" },
      7: { label: "Mistrovský", hint: "Hluboké počítání variant (typicky 1–4 s podle pozice).", tier: "normal" },
      8: { label: "Expert", hint: "Velmi náročné na výpočet (několik sekund, v koncovce bleskové).", tier: "normal" },
      9: { label: "Velmistr", hint: "Ve střední hře může tah trvat déle. Kdykoli lze kliknout „Zastavit & hrát“.", tier: "heavy" },
      10: { label: "Velmistr+", hint: "Vysoká hloubka: v koncovkách bleskové; ve střední hře pomůže časový limit.", tier: "heavy" },
      11: { label: "Super GM I", hint: "Velmi hluboké počítání. Ve složitých pozicích doporučujeme nastavit časový limit.", tier: "heavy" },
      12: { label: "Super GM II", hint: "Náročné na CPU; v koncovkách s málo figurkami stále rychlé.", tier: "heavy" },
      13: { label: "Špička", hint: "Dlouhý výpočet ve střední hře — tlačítko „Zastavit & hrát“ okamžitě zahraje nejlepší dosavadní tah.", tier: "heavy" },
      14: { label: "Extrém 14", hint: "Extrémní hloubka: v plných pozicích může běžet minuty, v jednoduchých koncovkách sekundy.", tier: "extreme" },
      15: { label: "Extrém 15", hint: "Extrémní hloubka: prakticky jen pro koncovky nebo s časovým limitem / ručním zastavením.", tier: "extreme" },
      16: { label: "Extrém 16", hint: "Extrémní hloubka: vyhledávání vynucených matů a koncovek.", tier: "extreme" },
      17: { label: "Extrém 17", hint: "Extrémní hloubka: bez časového limitu počítá ve střední hře velmi dlouho.", tier: "extreme" },
      18: { label: "Extrém 18", hint: "Extrémní hloubka: ideální pro analýzu věžových a pěšcových koncovek.", tier: "extreme" },
      19: { label: "Extrém 19", hint: "Téměř maximum: ve střední hře zastav pomocí „Zastavit & hrát“ nebo limitu.", tier: "extreme" },
      20: { label: "Maximální", hint: "Maximální hloubka 20! V jednoduchých koncovkách dojde až do dna, jinak běží do limitu či ručního stopnutí.", tier: "extreme" },
      21: { label: "!? Tricky", hint: "Hlubší riskantní režim: hledá šachy, gambity a jiné tahy s převráceným potenciálem — pokud se podaří, vydělá materiál nebo iniciativu.", tier: "tricky" },
      22: { label: "Naštvaní", hint: "Extrémní režim: nejprve hledá mat, potom bere co nejcennější okamžitě dostupnou figuru. Tahy mohou být vysoce riskantní.", tier: "rage" },
      23: { label: "AI Learner", hint: "AI sleduje tvé tahy a vzory, predikuje tvou další reakci a připravuje proti ní protivýhodu. Čím déle hraješ, tím více tě poznává.", tier: "learner" },
      24: { label: "Remíza", hint: "Samostatný remízový režim s vlastní hloubkou 10. Vyhýbá se matům a upřednostňuje pat, remízu materiálem i vyrovnané pozice.", tier: "draw" },
    };

    // Definice kategorií hodnocení tahů při analýze partie
    const MOVE_CLASSES = {
      book:       { label: "Kniha",       symbol: "📖", bg: "#c29b61", fg: "#1c1306", order: 0 },
      best:       { label: "Nejlepší",    symbol: "★",  bg: "#8fc556", fg: "#11180b", order: 1 },
      excellent:  { label: "Výborný",     symbol: "✓",  bg: "#74b959", fg: "#0e190b", order: 2 },
      good:       { label: "Dobrý",       symbol: "•",  bg: "#9ec48f", fg: "#141c12", order: 3 },
      inaccuracy: { label: "Nepřesnost",  symbol: "?!", bg: "#f2c94c", fg: "#221a03", order: 4 },
      mistake:    { label: "Chyba",       symbol: "?",  bg: "#e5933a", fg: "#211203", order: 5 },
      blunder:    { label: "Hrubá chyba", symbol: "??", bg: "#e05b52", fg: "#ffffff", order: 6 },
    };

    /* =========================================================================
       3. ZVUKOVÁ SYNTÉZA (Tone.js s bezpečnou zálohou)
       ========================================================================= */
    let soundEnabled = true;
    let audioInitDone = false;
    let moveSynth = null;
    let alertSynth = null;

    function initAudio() {
      if (audioInitDone || !window.Tone) return;
      try {
        moveSynth = new Tone.MembraneSynth({
          pitchDecay: 0.025,
          octaves: 3,
          envelope: { attack: 0.002, decay: 0.09, sustain: 0, release: 0.04 },
        }).toDestination();
        moveSynth.volume.value = -10;

        alertSynth = new Tone.Synth({
          oscillator: { type: "triangle" },
          envelope: { attack: 0.005, decay: 0.14, sustain: 0, release: 0.1 },
        }).toDestination();
        alertSynth.volume.value = -14;
        audioInitDone = true;
      } catch (err) {
        audioInitDone = false;
      }
    }

    function playSound(kind) {
      if (!soundEnabled || !window.Tone) return;
      try {
        if (!audioInitDone) initAudio();
        if (!moveSynth) return;
        if (Tone.context.state !== "running") Tone.start().catch(() => {});
        const now = Tone.now();
        if (kind === "move") {
          moveSynth.triggerAttackRelease("C3", "32n", now);
        } else if (kind === "capture") {
          moveSynth.triggerAttackRelease("F2", "24n", now);
          moveSynth.triggerAttackRelease("A2", "32n", now + 0.02);
        } else if (kind === "castle") {
          moveSynth.triggerAttackRelease("C3", "32n", now);
          moveSynth.triggerAttackRelease("D3", "32n", now + 0.09);
        } else if (kind === "check") {
          alertSynth.triggerAttackRelease("E5", "16n", now);
          alertSynth.triggerAttackRelease("A5", "16n", now + 0.07);
        } else if (kind === "gameover") {
          alertSynth.triggerAttackRelease("C4", "8n", now);
          alertSynth.triggerAttackRelease("E4", "8n", now + 0.1);
          alertSynth.triggerAttackRelease("G4", "4n", now + 0.2);
        }
      } catch (err) {
        // Zvuk je volitelný, chybu bezpečně ignorujeme
      }
    }

    /* =========================================================================
       4. STAV APLIKACE A SPRÁVA WEB WORKERU
       ========================================================================= */
    const uiEngine = createChessEngine();
    const reviewEngine = createChessEngine();

    const state = {
      startFen: uiEngine.START_FEN,
      movesUci: [],     // Historie UCI tahů pro rekonstrukci ve workeru
      sanList: [],      // Historie tahů v notaci SAN s figurkami
      mode: "pvai",     // 'pvai' | 'pvp' | 'aivai'
      playerColor: "w", // 'w' | 'b'
      flipped: false,
      depth: 5,
      timeLimitMs: 0,
      useBook: true,
      showPvArrow: true,
      selectedSq: -1,
      legalForSelected: [],
      lastMoveUci: null,
      pendingPromo: null, // array of legal promo moves
      gameStatus: { state: "ongoing", winner: null },
      whiteEval: 0,
      lastProgress: null,
      hintArrow: null,  // { from, to, color }
      hintArrows: [],
      thinking: false,
      thinkingPurpose: null, // 'move' | 'hint'
      activeReqId: 0,
      activePositionKey: "",
      modalDismissed: false,
      aiVsAiTimer: null,
      animating: false,
      animToken: 0,
      adaptiveProfile: { contexts: {} },
    };

    const ADAPTIVE_PROFILE_KEY = "chess_engine_adaptive_profile_v1";
    try {
      const savedAdaptiveProfile = JSON.parse(localStorage.getItem(ADAPTIVE_PROFILE_KEY) || "null");
      if (savedAdaptiveProfile && savedAdaptiveProfile.contexts) {
        state.adaptiveProfile = savedAdaptiveProfile;
      }
    } catch (err) {
      state.adaptiveProfile = { contexts: {} };
    }

    function adaptiveContext(side) {
      const history = state.movesUci.slice(-8).join(" ");
      return `${side}|${history}`;
    }

    function recordAdaptiveMove(side, uci) {
      if (!uci) return;
      const context = adaptiveContext(side);
      if (!state.adaptiveProfile.contexts[context]) {
        state.adaptiveProfile.contexts[context] = {};
      }
      const counts = state.adaptiveProfile.contexts[context];
      counts[uci] = (counts[uci] || 0) + 1;
      try {
        localStorage.setItem(ADAPTIVE_PROFILE_KEY, JSON.stringify(state.adaptiveProfile));
      } catch (err) {
        // Profil je pouze volitelná znalost, lokální úložiště nemusí být dostupné.
      }
    }

    function predictAdaptiveMoves() {
      const humanSide = state.mode === "pvai"
        ? state.playerColor
        : (uiEngine.getSide() === "w" ? "b" : "w");
      const fullContext = adaptiveContext(humanSide);
      const exact = state.adaptiveProfile.contexts[fullContext];
      const merged = exact ? { ...exact } : {};

      // Při neznámé pozici zkusí kratší vzory koncovky historie.
      const history = state.movesUci.slice(-6);
      for (let len = 6; len >= 2 && history.length > 0; len--) {
        if (history.length < len) continue;
        const suffix = history.slice(-len).join(" ");
        const prefix = `${humanSide}|${suffix}`;
        const bucket = state.adaptiveProfile.contexts[prefix];
        if (!bucket) continue;
        for (const [uci, count] of Object.entries(bucket)) {
          merged[uci] = (merged[uci] || 0) + count;
        }
      }

      return Object.entries(merged)
        .sort((a, b) => b[1] - a[1])
        .slice(0, 5)
        .map(([uci]) => uci);
    }

    // Stav režimu zpětné analýzy partie
    const analysis = {
      active: false,
      running: false,
      depth: 10,
      cursor: 0,
      positions: [],    // [0..N] výsledky z enginu pro každou pozici
      moves: [],        // [0..N-1] vypočtené klasifikace a metriky jednotlivých tahů
      summary: null,    // souhrnné statistiky pro bílého a černého
      filterErrors: false,
      showBestArrow: true,
      reqId: 0,
      doneCount: 0,
      totalCount: 0,
      worker: null,
      gameKey: "",
    };

    let worker = null;
    let workerBlobUrl = null;
    let useFallbackSync = false;

    const dom = {
      grid: document.getElementById("chess-grid"),
      boardFrame: document.getElementById("board-frame"),
      arrowLayer: document.getElementById("arrow-layer"),
      overlayLayer: document.getElementById("overlay-layer"),
      promoModal: document.getElementById("promo-modal"),
      promoChoices: document.getElementById("promo-choices"),
      promoCancel: document.getElementById("promo-cancel"),
      gameoverModal: document.getElementById("gameover-modal"),
      gameoverIcon: document.getElementById("gameover-icon"),
      gameoverTitle: document.getElementById("gameover-title"),
      gameoverDesc: document.getElementById("gameover-desc"),
      statusMain: document.getElementById("status-main"),
      statusSub: document.getElementById("status-sub"),
      btnStatusAnalyze: document.getElementById("btn-status-analyze"),
      normalSidebar: document.getElementById("normal-sidebar"),
      analysisPanel: document.getElementById("analysis-panel"),
      thinkingDot: document.getElementById("thinking-dot"),
      workerPill: document.getElementById("worker-pill"),
      evalFillV: document.getElementById("eval-fill-v"),
      evalLabelVTop: document.getElementById("eval-label-v-top"),
      evalLabelVBot: document.getElementById("eval-label-v-bot"),
      depthSlider: document.getElementById("depth-slider"),
      depthValue: document.getElementById("depth-value"),
      depthTier: document.getElementById("depth-tier"),
      depthHint: document.getElementById("depth-hint"),
      depthPills: document.getElementById("depth-pills"),
      timeLimit: document.getElementById("time-limit"),
      toggleBook: document.getElementById("toggle-book"),
      togglePvArrow: document.getElementById("toggle-pv-arrow"),
      sideRow: document.getElementById("side-row"),
      btnNew: document.getElementById("btn-new"),
      btnUndo: document.getElementById("btn-undo"),
      btnHint: document.getElementById("btn-hint"),
      hintStatus: document.getElementById("hint-status"),
      hintOptions: document.getElementById("hint-options"),
      btnStop: document.getElementById("btn-stop"),
      btnFlip: document.getElementById("btn-flip"),
      btnSound: document.getElementById("btn-sound"),
      soundIcon: document.getElementById("sound-icon"),
      btnCopyPgn: document.getElementById("btn-copy-pgn"),
      btnCopyFen: document.getElementById("btn-copy-fen"),
      btnLoadFen: document.getElementById("btn-load-fen"),
      fenInput: document.getElementById("fen-input"),
      btnGoAnalyze: document.getElementById("btn-go-analyze"),
      btnGoNew: document.getElementById("btn-go-new"),
      btnGoClose: document.getElementById("btn-go-close"),
      statDepthLabel: document.getElementById("stat-depth-label"),
      depthProgressBar: document.getElementById("depth-progress-bar"),
      statEval: document.getElementById("stat-eval"),
      statNodes: document.getElementById("stat-nodes"),
      statTt: document.getElementById("stat-tt"),
      statTime: document.getElementById("stat-time"),
      statPv: document.getElementById("stat-pv"),
      movesList: document.getElementById("moves-list"),
      topDot: document.getElementById("top-player-dot"),
      topName: document.getElementById("top-player-name"),
      topCaptured: document.getElementById("top-captured"),
      topMatDiff: document.getElementById("top-mat-diff"),
      topBadge: document.getElementById("top-badge"),
      botDot: document.getElementById("bot-player-dot"),
      botName: document.getElementById("bot-player-name"),
      botCaptured: document.getElementById("bot-captured"),
      botMatDiff: document.getElementById("bot-mat-diff"),
      botBadge: document.getElementById("bot-badge"),
      toast: document.getElementById("toast"),
      // Prvky panelu analýzy
      anResultSubtitle: document.getElementById("analysis-result-subtitle"),
      btnAnClose: document.getElementById("btn-analysis-close"),
      btnAnRun: document.getElementById("btn-analysis-run"),
      anProgressText: document.getElementById("analysis-progress-text"),
      anProgressPct: document.getElementById("analysis-progress-pct"),
      anProgressBar: document.getElementById("analysis-progress-bar"),
      anWhiteLabel: document.getElementById("an-white-label"),
      anWhiteAcc: document.getElementById("an-white-acc"),
      anWhiteAccBar: document.getElementById("an-white-acc-bar"),
      anWhiteAcpl: document.getElementById("an-white-acpl"),
      anWhiteCounts: document.getElementById("an-white-counts"),
      anBlackLabel: document.getElementById("an-black-label"),
      anBlackAcc: document.getElementById("an-black-acc"),
      anBlackAccBar: document.getElementById("an-black-acc-bar"),
      anBlackAcpl: document.getElementById("an-black-acpl"),
      anBlackCounts: document.getElementById("an-black-counts"),
      anSummaryBanner: document.getElementById("an-summary-banner"),
      anSummaryText: document.getElementById("an-summary-text"),
      anJumpWorst: document.getElementById("an-jump-worst"),
      anGraphEval: document.getElementById("an-graph-eval"),
      anGraphWrap: document.getElementById("an-graph-wrap"),
      anGraphSvg: document.getElementById("an-graph-svg"),
      anCoachBadge: document.getElementById("an-coach-badge"),
      anCoachMove: document.getElementById("an-coach-move"),
      anCoachDelta: document.getElementById("an-coach-delta"),
      anCoachText: document.getElementById("an-coach-text"),
      anCoachBestRow: document.getElementById("an-coach-best-row"),
      anCoachBest: document.getElementById("an-coach-best"),
      anCoachPv: document.getElementById("an-coach-pv"),
      anNavFirst: document.getElementById("an-nav-first"),
      anNavPrev: document.getElementById("an-nav-prev"),
      anNavCounter: document.getElementById("an-nav-counter"),
      anNavNext: document.getElementById("an-nav-next"),
      anNavLast: document.getElementById("an-nav-last"),
      anToggleArrow: document.getElementById("an-toggle-arrow"),
      anMovesList: document.getElementById("an-moves-list"),
    };

    let toastTimer = null;
    function showToast(msg) {
      dom.toast.textContent = msg;
      dom.toast.classList.add("show");
      clearTimeout(toastTimer);
      toastTimer = setTimeout(() => dom.toast.classList.remove("show"), 2500);
    }

    function copyText(text, successMsg) {
      try {
        const ta = document.createElement("textarea");
        ta.value = text;
        ta.style.position = "fixed";
        ta.style.left = "-9999px";
        document.body.appendChild(ta);
        ta.focus();
        ta.select();
        const ok = document.execCommand("copy");
        document.body.removeChild(ta);
        showToast(ok ? successMsg : "Kopírování selhalo.");
      } catch (err) {
        showToast("Kopírování není dostupné.");
      }
    }

    function ensureWorkerBlobUrl() {
      if (!workerBlobUrl) {
        const code = createChessEngine.toString() + "\n" + workerEntry.toString() + "\nworkerEntry();";
        const blob = new Blob([code], { type: "application/javascript" });
        workerBlobUrl = URL.createObjectURL(blob);
      }
      return workerBlobUrl;
    }

    function spawnWorker() {
      terminateWorker();
      try {
        worker = new Worker(ensureWorkerBlobUrl());
        worker.onmessage = handleWorkerMessage;
        worker.onerror = () => {
          useFallbackSync = true;
          dom.workerPill.textContent = "MAIN THREAD";
          dom.workerPill.className = "text-[10px] font-mono-tech font-semibold px-2 py-1 rounded-md bg-[#2d251b] text-[#e8b365] border border-[#524029] shrink-0";
          terminateWorker();
          if (state.thinking) {
            const fallbackDepth = state.thinkingPurpose === "hint"
              ? Math.max(1, Math.min(state.depth, 10))
              : state.depth;
            runSearchFallback(state.activeReqId, state.thinkingPurpose || "move", fallbackDepth, state.timeLimitMs);
          }
        };
        useFallbackSync = false;
        dom.workerPill.textContent = "WORKER";
        dom.workerPill.className = "text-[10px] font-mono-tech font-semibold px-2 py-1 rounded-md bg-[#232a1d] text-[#9ad061] border border-[#38472b] shrink-0";
      } catch (err) {
        useFallbackSync = true;
        dom.workerPill.textContent = "MAIN THREAD";
        dom.workerPill.className = "text-[10px] font-mono-tech font-semibold px-2 py-1 rounded-md bg-[#2d251b] text-[#e8b365] border border-[#524029] shrink-0";
      }
    }

    function terminateWorker() {
      if (worker) {
        try { worker.terminate(); } catch (err) {}
        worker = null;
      }
    }

    /* =========================================================================
       5. FORMÁTOVÁNÍ A TELEMETRIE
       ========================================================================= */
    function formatEval(scoreWhite) {
      if (Math.abs(scoreWhite) >= uiEngine.MATE_THRESHOLD) {
        const plies = uiEngine.MATE_SCORE - Math.abs(scoreWhite);
        const moves = Math.max(1, Math.ceil(plies / 2));
        return (scoreWhite > 0 ? "+M" : "-M") + moves;
      }
      const pawns = scoreWhite / 100;
      return (pawns > 0 ? "+" : "") + pawns.toFixed(2);
    }

    function formatShortEval(scoreWhite) {
      if (Math.abs(scoreWhite) >= uiEngine.MATE_THRESHOLD) {
        const plies = uiEngine.MATE_SCORE - Math.abs(scoreWhite);
        const moves = Math.max(1, Math.ceil(plies / 2));
        return (scoreWhite > 0 ? "M" : "-M") + moves;
      }
      const pawns = scoreWhite / 100;
      return (pawns >= 0 ? "+" : "") + pawns.toFixed(1);
    }

    function formatNodes(n) {
      if (n >= 1_000_000) return (n / 1_000_000).toFixed(2).replace(".", ",") + " M";
      if (n >= 1_000) return Math.round(n / 1000) + " k";
      return String(n);
    }

    function formatPvAsSanFromPly(pvUci, plyCount, maxLen = 10) {
      if (!pvUci || pvUci.length === 0) return "—";
      const clone = createChessEngine();
      clone.loadFen(state.startFen);
      const limit = Math.min(plyCount, state.movesUci.length);
      for (let i = 0; i < limit; i++) {
        clone.playUciMove(state.movesUci[i]);
      }
      const parts = [];
      for (let i = 0; i < Math.min(pvUci.length, maxLen); i++) {
        const legal = clone.generateLegalMovesList();
        const found = legal.find((m) => clone.moveToUci(m) === pvUci[i]);
        if (!found) break;
        const turnPrefix = clone.getSide() === "w"
          ? clone.getFullmove() + ". "
          : (i === 0 ? clone.getFullmove() + "... " : "");
        parts.push(turnPrefix + clone.moveToSan(found, true));
        clone.makeMove(found);
      }
      return parts.join(" ") || "—";
    }

    function formatPvAsSan(pvUci) {
      return formatPvAsSanFromPly(pvUci, state.movesUci.length, 10);
    }

    function formatSingleMoveSanAtPly(uci, plyIndex) {
      if (!uci) return "—";
      const clone = createChessEngine();
      clone.loadFen(state.startFen);
      for (let i = 0; i < plyIndex; i++) {
        clone.playUciMove(state.movesUci[i]);
      }
      const legal = clone.generateLegalMovesList();
      const found = legal.find((m) => clone.moveToUci(m) === uci);
      if (!found) return uci;
      return clone.moveToSan(found, true);
    }

    function updateEvalBar(scoreWhite) {
      let pct;
      if (Math.abs(scoreWhite) >= uiEngine.MATE_THRESHOLD) {
        pct = scoreWhite > 0 ? 100 : 0;
      } else {
        // Sigmoidální křivka pro přirozený pohyb baru
        const winProb = 1 / (1 + Math.exp(-scoreWhite / 260));
        pct = Math.max(2, Math.min(98, winProb * 100));
      }
      const txt = formatShortEval(scoreWhite);

      dom.evalFillV.style.height = pct + "%";
      if (scoreWhite >= 0) {
        dom.evalLabelVBot.textContent = txt;
        dom.evalLabelVTop.textContent = "";
      } else {
        dom.evalLabelVTop.textContent = txt;
        dom.evalLabelVBot.textContent = "";
      }
    }

    function updateTelemetry(data, isFinal) {
      if (!data) return;
      const doneDepth = data.depth || 0;
      const activeDepth = data.searchingDepth || doneDepth;
      const target = data.targetDepth !== undefined ? data.targetDepth : state.depth;
      const pct = (data.isRandom || target === 0)
        ? 100
        : Math.min(100, Math.round((doneDepth / Math.max(1, target)) * 100));

      if (dom.statDepthLabel) dom.statDepthLabel.textContent = data.isRandom
        ? "Náhodný (0)"
        : data.fromBook
          ? "Kniha"
          : isFinal
            ? `${doneDepth} / ${target}`
            : `${doneDepth} (počítám ${activeDepth}) / ${target}`;
      if (dom.depthProgressBar) dom.depthProgressBar.style.width = ((data.fromBook || data.isRandom) ? 100 : isFinal ? Math.max(pct, 100) : pct) + "%";

      if (dom.statEval) dom.statEval.textContent = formatEval(data.scoreWhite);
      state.whiteEval = data.scoreWhite;
      if (!analysis.active) {
        updateEvalBar(data.scoreWhite);
      }

      if (data.isRandom) {
        if (dom.statNodes) dom.statNodes.textContent = "Náhodný výběr";
        if (dom.statTt) dom.statTt.textContent = "—";
        if (dom.statTime) dom.statTime.textContent = "< 1 ms";
      } else if (data.fromBook) {
        if (dom.statNodes) dom.statNodes.textContent = "Zahajovací kniha";
        if (dom.statTt) dom.statTt.textContent = "—";
        if (dom.statTime) dom.statTime.textContent = "< 1 ms";
      } else {
        const npsStr = data.nps >= 1000 ? `${Math.round(data.nps / 1000)} kN/s` : `${data.nps} N/s`;
        if (dom.statNodes) dom.statNodes.textContent = `${formatNodes(data.nodes)} (${npsStr})`;
        if (dom.statTt) dom.statTt.textContent = `${data.ttHitRate || 0} %`;
        if (dom.statTime) dom.statTime.textContent = data.elapsedMs >= 1000
          ? (data.elapsedMs / 1000).toFixed(2).replace(".", ",") + " s"
          : `${data.elapsedMs} ms`;
      }

      if (dom.statPv) dom.statPv.textContent = formatPvAsSan(data.pvUci);

      if (!analysis.active && state.showPvArrow && data.bestMoveUci) {
        state.hintArrow = {
          from: data.bestMoveUci.slice(0, 2),
          to: data.bestMoveUci.slice(2, 4),
          color: state.thinkingPurpose === "hint" ? "#f5b841" : "#8fc556",
        };
        drawArrows();
      }
    }

    function resetTelemetry() {
      if (dom.statDepthLabel) dom.statDepthLabel.textContent = state.depth === 0 ? "0 / 0 (náhodný)" : `0 / ${state.depth}`;
      if (dom.depthProgressBar) dom.depthProgressBar.style.width = "0%";
      if (dom.statEval) dom.statEval.textContent = formatEval(state.whiteEval);
      if (dom.statNodes) dom.statNodes.textContent = "—";
      if (dom.statTt) dom.statTt.textContent = "—";
      if (dom.statTime) dom.statTime.textContent = "—";
      if (dom.statPv) dom.statPv.textContent = "—";
    }

    /* =========================================================================
       6. KOMUNIKACE S WORKEREM A ŘÍZENÍ AI TAHŮ
       ========================================================================= */
    function setThinking(active, purpose = null) {
      state.thinking = active;
      state.thinkingPurpose = active ? purpose : null;
      dom.thinkingDot.classList.toggle("hidden", !active);
      dom.btnStop.disabled = !active;
      dom.btnStop.classList.toggle("btn-stop-active", active);
      dom.btnHint.disabled = active || state.gameStatus.state !== "ongoing" || analysis.active;
      updateStatusUI();
    }

    function clearHintOptions(message = "") {
      dom.hintOptions.replaceChildren();
      state.hintArrow = null;
      state.hintArrows = [];
      drawArrows();
      dom.hintStatus.textContent = message;
      dom.hintStatus.hidden = !message;
    }

    function updateHintProgress(data) {
      if (!data || state.thinkingPurpose !== "hint") return;
      const currentDepth = data.searchingDepth || data.depth || 0;
      const targetDepth = data.targetDepth || currentDepth;
      const rootProgress = data.currentRootIndex && data.rootMoveCount
        ? ` · tah ${data.currentRootIndex}/${data.rootMoveCount}`
        : "";
      dom.hintStatus.hidden = false;
      dom.hintStatus.textContent = `Engine počítá tři tahy · hloubka ${currentDepth}/${targetDepth}${rootProgress}…`;
    }

    function cancelSearch(keepArrow) {
      state.animToken++;
      state.animating = false;
      dom.overlayLayer.querySelectorAll(".floating-piece").forEach((el) => el.remove());
      if (state.aiVsAiTimer) {
        clearTimeout(state.aiVsAiTimer);
        state.aiVsAiTimer = null;
      }
      if (state.thinking) {
        state.activeReqId++;
        if (!useFallbackSync) spawnWorker();
        setThinking(false);
      }
      if (!keepArrow) {
        state.hintArrow = null;
        state.hintArrows = [];
        drawArrows();
      }
    }

    function startSearch(purpose) {
      if (state.gameStatus.state !== "ongoing" || analysis.active) return;
      cancelSearch(false);

      const reqId = ++state.activeReqId;
      state.activePositionKey = uiEngine.getFen();
      state.lastProgress = null;
      if (purpose === "hint") {
        dom.hintOptions.replaceChildren();
        dom.hintStatus.hidden = false;
        dom.hintStatus.textContent = "Engine hledá tři nejlepší tahy…";
      }
      setThinking(true, purpose);
      // Tahy vždy počítá engine, i při náhodné obtížnosti hry.
      const searchDepth = purpose === "hint"
        ? Math.max(4, Math.min(state.depth || 5, 7))
        : state.depth;
      const limitMs = purpose === "hint"
        ? (state.timeLimitMs || 3000)
        : state.timeLimitMs;

      if (dom.statDepthLabel) dom.statDepthLabel.textContent = searchDepth === 0 ? "0 / 0 (náhodný)" : `0 / ${searchDepth}`;
      if (dom.depthProgressBar) dom.depthProgressBar.style.width = "4%";

      if (useFallbackSync || !worker) {
        runSearchFallback(reqId, purpose, searchDepth, limitMs);
        return;
      }

      worker.postMessage({
        type: "search",
        reqId,
        purpose,
        startFen: state.startFen,
        movesUci: state.movesUci,
        depth: searchDepth,
        timeLimitMs: limitMs,
        multiPv: purpose === "hint" ? 3 : 0,
        useBook: purpose === "move" && state.useBook && searchDepth > 0,
        predictedHumanMoves: state.depth === 23 ? predictAdaptiveMoves() : [],
      });
    }

    function runSearchFallback(reqId, purpose, searchDepth, limitMs) {
      setTimeout(() => {
        if (reqId !== state.activeReqId) return;
        const clone = createChessEngine();
        clone.loadFen(state.startFen);
        for (let i = 0; i < state.movesUci.length; i++) clone.playUciMove(state.movesUci[i]);
        const result = clone.search({
          depth: searchDepth === 23 ? 23 : Math.min(searchDepth, 6),
          timeLimitMs: limitMs || 2500,
          multiPv: purpose === "hint" ? 3 : 0,
          useBook: purpose === "move" && state.useBook && searchDepth > 0,
          predictedHumanMoves: searchDepth === 23 ? predictAdaptiveMoves() : [],
        });
        handleSearchComplete(reqId, purpose, result);
      }, 30);
    }

    function handleWorkerMessage(ev) {
      const msg = ev.data;
      if (!msg || msg.reqId !== state.activeReqId) return;
      if (state.activePositionKey !== uiEngine.getFen()) {
        cancelSearch(false);
        clearHintOptions();
        return;
      }

      if (msg.type === "progress") {
        state.lastProgress = msg.data;
        updateHintProgress(msg.data);
        updateTelemetry(msg.data, false);
        updateStatusUI();
      } else if (msg.type === "done") {
        handleSearchComplete(msg.reqId, msg.purpose, msg.data);
      } else if (msg.type === "error") {
        const purpose = state.thinkingPurpose;
        setThinking(false);
        if (msg.purpose === "hint" || purpose === "hint") {
          clearHintOptions("Výpočet nejlepších tahů selhal. Zkus to znovu.");
        }
        showToast("Chyba při výpočtu tahu.");
      }
    }

    function explainHintMove(move) {
      const capture = uiEngine.mCap(move);
      const promotion = uiEngine.mPromo(move);
      const movedPiece = uiEngine.mMoved(move) & 7;
      const from = uiEngine.mFrom(move);
      const to = uiEngine.mTo(move);
      const isCastle = (move & uiEngine.FLAG_CASTLE) !== 0;
      uiEngine.makeMove(move);
      const status = uiEngine.getGameStatus();
      const givesCheck = uiEngine.isInCheck(uiEngine.getSide());
      uiEngine.undoMove();

      if (status.state === "checkmate") return "Dává šachmat a okamžitě ukončuje partii.";
      if (promotion) return "Proměňuje pěšce a výrazně posiluje útok.";
      if (capture) return "Získává materiál odebráním soupeřovy figury.";
      if (givesCheck) return "Dává šach a nutí soupeře reagovat.";
      if (isCastle) return "Schovává krále do bezpečí a zapojuje věž.";

      const startRank = uiEngine.getSide() === "w" ? 7 : 0;
      if ((movedPiece === uiEngine.KNIGHT || movedPiece === uiEngine.BISHOP) &&
          uiEngine.rankOf(from) === startRank) {
        return "Rozvíjí figuru a připravuje ji do hry.";
      }

      const targetFile = uiEngine.fileOf(to);
      const targetRank = uiEngine.rankOf(to);
      if (targetFile >= 2 && targetFile <= 5 && targetRank >= 2 && targetRank <= 5) {
        return movedPiece === uiEngine.PAWN
          ? "Získává prostor a podporuje boj o střed šachovnice."
          : "Zlepšuje vliv figury na centrální pole.";
      }
      return "Zlepšuje postavení figury a připravuje další plán.";
    }

    function showHintChoices(result) {
      const legalMoves = uiEngine.generateLegalMovesList();
      const seen = new Set();
      const choices = (Array.isArray(result.topMoves) ? result.topMoves : [])
        .slice(0, 3)
        .filter((candidate) => {
          if (!candidate || !candidate.uci || seen.has(candidate.uci)) return false;
          seen.add(candidate.uci);
          return true;
        })
        .map((candidate) => {
          const move = legalMoves.find((legal) => uiEngine.moveToUci(legal) === candidate.uci);
          return move ? { ...candidate, move } : null;
        })
        .filter(Boolean);

      const arrowColors = ["#f5b841", "#58b8e8", "#cf83e7"];
      state.hintArrow = null;
      state.hintArrows = choices.map((candidate, index) => ({
        uci: candidate.uci,
        from: candidate.uci.slice(0, 2),
        to: candidate.uci.slice(2, 4),
        color: arrowColors[index],
        visible: true,
      }));

      dom.hintOptions.replaceChildren();
      dom.hintStatus.textContent = choices.length
        ? `Hloubka ${result.depth || 0} · klikni na tah a skryj nebo zobraz jeho šipku`
        : "Engine nenašel žádný legální tah.";
      dom.hintStatus.hidden = false;

      choices.forEach((candidate, index) => {
        const button = document.createElement("button");
        button.type = "button";
        button.className = "best-move-button is-visible";
        button.setAttribute("aria-pressed", "true");
        const san = formatSingleMoveSanAtPly(candidate.uci, state.movesUci.length);
        const reasonText = explainHintMove(candidate.move);
        button.setAttribute("aria-label", `${index + 1}. nejlepší tah ${san}. Hodnocení bílého ${formatEval(candidate.scoreWhite)}. ${reasonText}`);
        button.title = reasonText;

        const rank = document.createElement("span");
        rank.className = "best-move-rank";
        rank.textContent = `${index + 1}.`;
        rank.style.color = arrowColors[index];
        const moveName = document.createElement("strong");
        moveName.className = "best-move-san";
        moveName.textContent = san;
        const evaluation = document.createElement("span");
        evaluation.className = "best-move-eval";
        evaluation.textContent = formatEval(candidate.scoreWhite);
        button.append(rank, moveName, evaluation);

        button.addEventListener("click", () => {
          const arrow = state.hintArrows.find((item) => item.uci === candidate.uci);
          if (!arrow) return;
          arrow.visible = !arrow.visible;
          button.setAttribute("aria-pressed", String(arrow.visible));
          button.classList.toggle("is-visible", arrow.visible);
          drawArrows();
        });
        dom.hintOptions.appendChild(button);
      });
      drawArrows();
    }

    function handleSearchComplete(reqId, purpose, result) {
      if (reqId !== state.activeReqId) return;
      if (state.activePositionKey !== uiEngine.getFen()) {
        setThinking(false);
        clearHintOptions();
        return;
      }
      state.lastProgress = result;
      setThinking(false);
      updateTelemetry(result, true);

      if (purpose === "hint") {
        if (result && result.bestMoveUci) {
          showHintChoices(result);
        } else {
          clearHintOptions("V této pozici nejsou žádné legální tahy.");
        }
        return;
      }

      if (!result || !result.bestMoveUci) return;

      const legal = uiEngine.generateLegalMovesList();
      const chosen = legal.find((m) => uiEngine.moveToUci(m) === result.bestMoveUci);
      if (!chosen) return;

      animateAndApplyMove(chosen, () => {
        if (state.mode === "aivai" && state.gameStatus.state === "ongoing") {
          state.aiVsAiTimer = setTimeout(() => {
            if (state.mode === "aivai" && state.gameStatus.state === "ongoing" && !state.thinking && !analysis.active) {
              startSearch("move");
            }
          }, 300);
        }
      });
    }

    function isHumanTurn() {
      if (analysis.active) return false;
      if (state.gameStatus.state !== "ongoing") return false;
      if (state.mode === "pvp") return true;
      if (state.mode === "aivai") return false;
      return uiEngine.getSide() === state.playerColor;
    }

    function maybeTriggerAi() {
      if (analysis.active) return;
      if (state.gameStatus.state !== "ongoing") return;
      if (state.mode === "aivai") {
        startSearch("move");
      } else if (state.mode === "pvai" && uiEngine.getSide() !== state.playerColor) {
        startSearch("move");
      }
    }

    /* =========================================================================
       7. VYKRESLOVÁNÍ ŠACHOVNICE, ŠIPEK A ANIMACÍ
       ========================================================================= */
    function displayToBoardRC(dispR, dispC) {
      return state.flipped ? [7 - dispR, 7 - dispC] : [dispR, dispC];
    }

    function boardToDisplayRC(r, c) {
      return state.flipped ? [7 - r, 7 - c] : [r, c];
    }

    function uciSqToBoardRC(uciSq) {
      const c = uciSq.charCodeAt(0) - 97;
      const r = 8 - (uciSq.charCodeAt(1) - 48);
      return [r, c];
    }

    function getSquareEl(r, c) {
      return dom.grid.querySelector(`.square[data-r="${r}"][data-c="${c}"]`);
    }

    function getActiveEngine() {
      return analysis.active ? reviewEngine : uiEngine;
    }

    let renderedBoardFen = null;

    function buildBoard() {
      const eng = getActiveEngine();

      const lastUci = analysis.active
        ? (analysis.cursor > 0 ? state.movesUci[analysis.cursor - 1] : null)
        : state.lastMoveUci;

      const lastFrom = lastUci ? lastUci.slice(0, 2) : null;
      const lastTo = lastUci ? lastUci.slice(2, 4) : null;
      const currentFen = eng.getFen();
      const pieceMoves = [];

      if (renderedBoardFen && renderedBoardFen !== currentFen && lastFrom && lastTo) {
        const [fromR, fromC] = uciSqToBoardRC(lastFrom);
        const [toR, toC] = uciSqToBoardRC(lastTo);
        const fromCell = getSquareEl(fromR, fromC);
        const toCell = getSquareEl(toR, toC);
        const oldFrom = fromCell && fromCell.querySelector(".piece-wrap");
        const oldTo = toCell && toCell.querySelector(".piece-wrap");
        const fromPiece = eng.getPieceAt(fromR, fromC);
        const toPiece = eng.getPieceAt(toR, toC);

        if (oldFrom && !oldFrom.classList.contains("hidden-temp") && !fromPiece && toPiece) {
          pieceMoves.push({ fromR, fromC, toR, toC, fromRect: oldFrom.getBoundingClientRect() });
        } else if (oldTo && !oldTo.classList.contains("hidden-temp") && fromPiece && !toPiece) {
          if (oldTo.dataset.pieceKey && oldTo.dataset.pieceKey[0] !== CODE_TO_KEY[fromPiece][0]) {
            pieceMoves.push({ toR: fromR, toC: fromC, morphAtDestination: true });
          } else {
            pieceMoves.push({
              fromR: toR,
              fromC: toC,
              toR: fromR,
              toC: fromC,
              fromRect: oldTo.getBoundingClientRect(),
            });
          }
        } else if (oldFrom && oldFrom.classList.contains("hidden-temp") && lastUci.length > 4 && toPiece) {
          pieceMoves.push({ toR, toC, morphAtDestination: true });
        }

        if (Math.abs(toC - fromC) === 2) {
          const rookFromC = toC > fromC ? 7 : 0;
          const rookToC = toC > fromC ? toC - 1 : toC + 1;
          const oldRookFrom = getSquareEl(fromR, rookFromC);
          const oldRookTo = getSquareEl(fromR, rookToC);
          const oldRook = oldRookFrom && oldRookFrom.querySelector(".piece-wrap");
          const oldRookAtTo = oldRookTo && oldRookTo.querySelector(".piece-wrap");
          const rookFrom = eng.getPieceAt(fromR, rookFromC);
          const rookTo = eng.getPieceAt(fromR, rookToC);

          if (oldRook && !oldRook.classList.contains("hidden-temp") && !rookFrom && rookTo) {
            pieceMoves.push({
              fromR,
              fromC: rookFromC,
              toR: fromR,
              toC: rookToC,
              fromRect: oldRook.getBoundingClientRect(),
            });
          } else if (
            oldRookAtTo &&
            !oldRookAtTo.classList.contains("hidden-temp") &&
            rookFrom &&
            !rookTo
          ) {
            pieceMoves.push({
              fromR,
              fromC: rookToC,
              toR: fromR,
              toC: rookFromC,
              fromRect: oldRookAtTo.getBoundingClientRect(),
            });
          }
        }
      }

      dom.grid.innerHTML = "";
      const sideToMove = eng.getSide();
      const inCheckSq = eng.isInCheck(sideToMove) ? eng.getKingSq(sideToMove) : -1;

      // Odznak hodnocení tahu přímo na cílovém poli v režimu analýzy
      const activeBadgeMove =
        analysis.active && analysis.cursor > 0 ? analysis.moves[analysis.cursor - 1] : null;
      const activeBadgeCls =
        activeBadgeMove && activeBadgeMove.cls ? MOVE_CLASSES[activeBadgeMove.cls] : null;

      const legalTargets = new Map();
      if (!analysis.active && state.selectedSq !== -1) {
        for (const m of state.legalForSelected) {
          const tSq = uiEngine.mTo(m);
          const isCap = uiEngine.mCap(m) !== 0;
          legalTargets.set(tSq, isCap);
        }
      }

      const files = "abcdefgh";

      for (let dr = 0; dr < 8; dr++) {
        for (let dc = 0; dc < 8; dc++) {
          const [r, c] = displayToBoardRC(dr, dc);
          const sq = uiEngine.sq0x88(r, c);
          const uci = files[c] + (8 - r);
          const isLight = (r + c) % 2 === 0;

          const cell = document.createElement("div");
          cell.className = "square " + (isLight ? "light" : "dark");
          cell.dataset.r = String(r);
          cell.dataset.c = String(c);
          cell.dataset.sq = String(sq);

          if (uci === lastFrom || uci === lastTo) {
            cell.classList.add("last-move");
          }
          if (!analysis.active && sq === state.selectedSq) {
            cell.classList.add("selected");
          }
          if (sq === inCheckSq) {
            cell.classList.add("in-check");
          }

          if (dc === 0) {
            const rankLbl = document.createElement("span");
            rankLbl.className = "coord-rank";
            rankLbl.textContent = String(8 - r);
            cell.appendChild(rankLbl);
          }
          if (dr === 7) {
            const fileLbl = document.createElement("span");
            fileLbl.className = "coord-file";
            fileLbl.textContent = files[c];
            cell.appendChild(fileLbl);
          }

          const piece = eng.getPieceAt(r, c);
          if (piece) {
            const key = CODE_TO_KEY[piece];
            const pWrap = document.createElement("div");
            pWrap.className = "piece-wrap";
            pWrap.dataset.pieceKey = key;
            pWrap.innerHTML = PIECE_SVGS[key];
            cell.appendChild(pWrap);
          }

          if (legalTargets.has(sq)) {
            const isCap = legalTargets.get(sq);
            const marker = document.createElement("div");
            marker.className = isCap ? "move-ring" : "move-dot";
            cell.appendChild(marker);
          }

          if (activeBadgeCls && uci === lastTo) {
            const badge = document.createElement("div");
            badge.className = "move-badge";
            badge.style.backgroundColor = activeBadgeCls.bg;
            badge.style.color = activeBadgeCls.fg;
            badge.textContent = activeBadgeCls.symbol;
            badge.title = activeBadgeCls.label;
            cell.appendChild(badge);
          }

          dom.grid.appendChild(cell);
        }
      }

      for (const move of pieceMoves) {
        const destination = getSquareEl(move.toR, move.toC);
        const newPiece = destination && destination.querySelector(".piece-wrap");
        if (!newPiece || typeof newPiece.animate !== "function") continue;
        const duration = window.matchMedia("(prefers-reduced-motion: reduce)").matches ? 1 : 260;
        if (move.morphAtDestination) {
          newPiece.animate(
            [
              { transform: "scale(0.55)", opacity: 0 },
              { transform: "scale(1)", opacity: 1 },
            ],
            { duration, easing: "cubic-bezier(0.22, 1, 0.36, 1)" }
          );
          continue;
        }
        const toRect = newPiece.getBoundingClientRect();
        newPiece.animate(
          [
            {
              transform: `translate(${move.fromRect.left - toRect.left}px, ${move.fromRect.top - toRect.top}px) scale(0.94)`,
              opacity: 0.72,
            },
            { transform: "translate(0, 0) scale(1)", opacity: 1 },
          ],
          {
            duration,
            easing: "cubic-bezier(0.22, 1, 0.36, 1)",
          }
        );
      }
      renderedBoardFen = currentFen;

      drawArrows();
      renderCapturedPieces();
      updatePlayerHeaders();
    }

    function drawArrows() {
      dom.arrowLayer.innerHTML = "";
      let arrow = null;

      if (analysis.active) {
        if (!analysis.showBestArrow) return;
        if (analysis.cursor > 0) {
          const mv = analysis.moves[analysis.cursor - 1];
          if (mv && mv.bestBeforeUci && mv.bestBeforeUci !== mv.playedUci && mv.cls !== "book" && mv.cls !== "best") {
            arrow = {
              from: mv.bestBeforeUci.slice(0, 2),
              to: mv.bestBeforeUci.slice(2, 4),
              color: "#52a4e8",
            };
          } else {
            const posAfter = analysis.positions[analysis.cursor];
            if (posAfter && posAfter.bestMoveUci) {
              arrow = {
                from: posAfter.bestMoveUci.slice(0, 2),
                to: posAfter.bestMoveUci.slice(2, 4),
                color: "#8fc556",
              };
            }
          }
        } else {
          const startPos = analysis.positions[0];
          if (startPos && startPos.bestMoveUci) {
            arrow = {
              from: startPos.bestMoveUci.slice(0, 2),
              to: startPos.bestMoveUci.slice(2, 4),
              color: "#8fc556",
            };
          }
        }
      } else {
        const arrows = state.hintArrows.length
          ? state.hintArrows.filter((item) => item.visible)
          : state.hintArrow ? [state.hintArrow] : [];
        return drawArrowList(arrows);
      }

      drawArrowList(arrow ? [arrow] : []);
    }

    function drawArrowList(arrows) {
      if (!arrows.length) return;
      const ns = "http://www.w3.org/2000/svg";
      arrows.forEach((arrow) => {
        const [fr, fc] = uciSqToBoardRC(arrow.from);
        const [tr, tc] = uciSqToBoardRC(arrow.to);
        const [fdr, fdc] = boardToDisplayRC(fr, fc);
        const [tdr, tdc] = boardToDisplayRC(tr, tc);

        const x1 = fdc * 100 + 50;
        const y1 = fdr * 100 + 50;
        const x2 = tdc * 100 + 50;
        const y2 = tdr * 100 + 50;

        const dx = x2 - x1;
        const dy = y2 - y1;
        const len = Math.hypot(dx, dy);
        if (len < 10) return;

        const ux = dx / len;
        const uy = dy / len;
        const headLen = 30;
        const headW = 24;
        const shaftEndX = x2 - ux * (headLen - 6);
        const shaftEndY = y2 - uy * (headLen - 6);
        const startX = x1 + ux * 16;
        const startY = y1 + uy * 16;
        const px = -uy;
        const py = ux;

        const pts = [
          `${x2},${y2}`,
          `${x2 - ux * headLen + px * headW},${y2 - uy * headLen + py * headW}`,
          `${x2 - ux * headLen - px * headW},${y2 - uy * headLen - py * headW}`,
        ].join(" ");

        const g = document.createElementNS(ns, "g");
        g.setAttribute("opacity", "0.84");

        const line = document.createElementNS(ns, "line");
        line.setAttribute("x1", String(startX));
        line.setAttribute("y1", String(startY));
        line.setAttribute("x2", String(shaftEndX));
        line.setAttribute("y2", String(shaftEndY));
        line.setAttribute("stroke", arrow.color);
        line.setAttribute("stroke-width", "18");
        line.setAttribute("stroke-linecap", "round");

        const head = document.createElementNS(ns, "polygon");
        head.setAttribute("points", pts);
        head.setAttribute("fill", arrow.color);

        g.appendChild(line);
        g.appendChild(head);
        dom.arrowLayer.appendChild(g);
      });
    }

    function countPiecesByFen(fen) {
      const counts = { P: 0, N: 0, B: 0, R: 0, Q: 0, p: 0, n: 0, b: 0, r: 0, q: 0 };
      const placement = fen.split(" ")[0];
      for (let i = 0; i < placement.length; i++) {
        const ch = placement[i];
        if (counts[ch] !== undefined) counts[ch]++;
      }
      return counts;
    }

    function renderCapturedPieces() {
      const eng = getActiveEngine();
      const base = countPiecesByFen(state.startFen);
      const curr = countPiecesByFen(eng.getFen());
      const vals = { P: 1, N: 3, B: 3, R: 5, Q: 9 };
      const order = ["Q", "R", "B", "N", "P"];

      const whiteLost = [];
      const blackLost = [];
      for (const t of order) {
        const lostW = Math.max(0, base[t] - curr[t]);
        for (let i = 0; i < lostW; i++) whiteLost.push("w" + t);
        const lt = t.toLowerCase();
        const lostB = Math.max(0, base[lt] - curr[lt]);
        for (let i = 0; i < lostB; i++) blackLost.push("b" + t);
      }

      let wMat = 0, bMat = 0;
      for (const t of order) {
        wMat += curr[t] * vals[t];
        bMat += curr[t.toLowerCase()] * vals[t];
      }
      const diff = wMat - bMat;

      const topColor = state.flipped ? "w" : "b";
      const botColor = state.flipped ? "b" : "w";

      const topPieces = topColor === "w" ? blackLost : whiteLost;
      const botPieces = botColor === "w" ? blackLost : whiteLost;
      const topAdv = topColor === "w" ? diff : -diff;
      const botAdv = botColor === "w" ? diff : -diff;

      dom.topCaptured.innerHTML = topPieces.map((k) => PIECE_SVGS[k]).join("");
      dom.botCaptured.innerHTML = botPieces.map((k) => PIECE_SVGS[k]).join("");
      dom.topMatDiff.textContent = topAdv > 0 ? `+${topAdv}` : "";
      dom.botMatDiff.textContent = botAdv > 0 ? `+${botAdv}` : "";
    }

    function updatePlayerHeaders() {
      const topColor = state.flipped ? "w" : "b";
      const botColor = state.flipped ? "b" : "w";
      const eng = getActiveEngine();

      const labelFor = (c) => {
        const cname = c === "w" ? "Bílý" : "Černý";
        if (state.mode === "pvp") return cname;
        if (state.mode === "aivai") return `${cname} (AI hl. ${state.depth})`;
        return c === state.playerColor ? `${cname} (Ty)` : `${cname} (Engine hl. ${state.depth})`;
      };

      dom.topDot.style.background = topColor === "w" ? "#f4f0e8" : "#1e1b18";
      dom.botDot.style.background = botColor === "w" ? "#f4f0e8" : "#1e1b18";
      dom.topName.textContent = labelFor(topColor);
      dom.botName.textContent = labelFor(botColor);

      const turn = eng.getSide();
      if (analysis.active) {
        dom.topBadge.textContent = "Analýza";
        dom.topBadge.classList.toggle("hidden", turn !== topColor);
        dom.botBadge.textContent = "Analýza";
        dom.botBadge.classList.toggle("hidden", turn !== botColor);
      } else {
        dom.topBadge.textContent = state.thinking && turn === topColor ? "Přemýšlí…" : "Na tahu";
        dom.botBadge.textContent = state.thinking && turn === botColor ? "Přemýšlí…" : "Na tahu";
        dom.topBadge.classList.toggle("hidden", !(state.gameStatus.state === "ongoing" && turn === topColor));
        dom.botBadge.classList.toggle("hidden", !(state.gameStatus.state === "ongoing" && turn === botColor));
      }
    }

    function updateStatusUI() {
      const st = state.gameStatus;
      const hasMoves = state.movesUci.length > 0;
      dom.btnStatusAnalyze.classList.toggle("hidden", analysis.active || !(st.state !== "ongoing" && hasMoves));

      if (analysis.active) {
        dom.statusMain.textContent = "Režim analýzy partie";
        dom.statusSub.textContent = `Prohlížíš tah ${analysis.cursor} z ${state.movesUci.length}`;
        return;
      }

      if (st.state === "checkmate") {
        const winner = st.winner === "w" ? "Bílý" : "Černý";
        dom.statusMain.textContent = `Šachmat — vyhrál ${winner}!`;
        dom.statusSub.textContent = `Konec partie po ${state.movesUci.length} půltazích`;
        return;
      }
      if (st.state === "stalemate") {
        dom.statusMain.textContent = "Pat — remíza";
        dom.statusSub.textContent = "Strana na tahu nemá žádný legální tah";
        return;
      }
      if (st.state === "draw_50") {
        dom.statusMain.textContent = "Remíza (pravidlo 50 tahů)";
        dom.statusSub.textContent = "100 půltahů bez tahu pěšcem nebo braní";
        return;
      }
      if (st.state === "draw_material") {
        dom.statusMain.textContent = "Remíza (nedostatek materiálu)";
        dom.statusSub.textContent = "Mat již není možný";
        return;
      }
      if (st.state === "draw_repetition") {
        dom.statusMain.textContent = "Remíza (trojité opakování)";
        dom.statusSub.textContent = "Pozice se zopakovala třikrát";
        return;
      }

      const side = uiEngine.getSide();
      const sideName = side === "w" ? "Bílý" : "Černý";
      const inChk = uiEngine.isInCheck(side);

      if (state.thinking) {
        const p = state.lastProgress;
        const label = state.thinkingPurpose === "hint" ? "Hledám nápovědu" : `Engine přemýšlí (${sideName})`;
        dom.statusMain.textContent = label + "…";
        if (state.depth === 0 && state.thinkingPurpose !== "hint") {
          dom.statusSub.textContent = "Hloubka 0 • náhodný legální tah";
        } else if (p && p.nodes) {
          const activeD = p.searchingDepth || p.depth;
          dom.statusSub.textContent = `Hloubka ${p.depth}/${p.targetDepth} (počítám ${activeD}) • ${formatNodes(p.nodes)} uzlů`;
        } else {
          const targetTxt = state.thinkingPurpose === "hint"
            ? Math.max(1, Math.min(state.depth, 10))
            : state.depth;
          dom.statusSub.textContent = `Cílová hloubka: ${targetTxt}`;
        }
      } else {
        let who = "";
        if (state.mode === "pvai") who = side === state.playerColor ? " (ty)" : " (engine)";
        dom.statusMain.textContent = `Na tahu: ${sideName}${who}${inChk ? " — ŠACH!" : ""}`;
        dom.statusSub.textContent = `Tah ${uiEngine.getFullmove()} • Hloubka enginu: ${state.depth}`;
      }
    }

    function renderMovesList() {
      if (state.sanList.length === 0) {
        dom.movesList.innerHTML = `<div class="text-[#7e776a] italic text-center py-8">Zatím nebyly zahrány žádné tahy.</div>`;
        return;
      }
      const startSide = state.startFen.split(" ")[1] === "b" ? "b" : "w";
      const baseNum = parseInt(state.startFen.split(" ")[5], 10) || 1;
      let html = `<table class="w-full border-collapse"><tbody>`;

      let idx = 0;
      let moveNum = baseNum;
      if (startSide === "b") {
        html += `<tr class="border-b border-[#221f1b]"><td class="w-9 text-[#8c8477] py-1">${moveNum}.</td><td class="py-1 text-[#6e675c]">…</td><td class="py-1 text-[#e6dfd3]">${state.sanList[idx++]}</td></tr>`;
        moveNum++;
      }
      while (idx < state.sanList.length) {
        const wSan = state.sanList[idx++] || "";
        const bSan = state.sanList[idx++] || "";
        html += `<tr class="border-b border-[#221f1b]"><td class="w-9 text-[#8c8477] py-1">${moveNum}.</td><td class="py-1 text-[#f3eee5] font-semibold">${wSan}</td><td class="py-1 text-[#d7cfc2]">${bSan}</td></tr>`;
        moveNum++;
      }
      html += `</tbody></table>`;
      dom.movesList.innerHTML = html;
      dom.movesList.scrollTop = dom.movesList.scrollHeight;
    }

    function buildPgn() {
      const result = state.gameStatus.state === "checkmate"
        ? (state.gameStatus.winner === "w" ? "1-0" : "0-1")
        : (state.gameStatus.state === "ongoing" ? "*" : "1/2-1/2");

      const header = [
        `[Event "Šachový Engine (hloubka ${state.depth})"]`,
        `[Site "Lokální hra"]`,
        `[White "${state.mode === "pvai" && state.playerColor === "b" ? "Engine" : "Bílý"}"]`,
        `[Black "${state.mode === "pvai" && state.playerColor === "w" ? "Engine" : "Černý"}"]`,
        `[Result "${result}"]`,
      ];
      if (state.startFen !== uiEngine.START_FEN) {
        header.push(`[FEN "${state.startFen}"]`);
        header.push(`[SetUp "1"]`);
      }

      const startSide = state.startFen.split(" ")[1] === "b" ? "b" : "w";
      const baseNum = parseInt(state.startFen.split(" ")[5], 10) || 1;
      const body = [];
      let i = 0;
      let n = baseNum;
      if (startSide === "b" && i < state.sanList.length) {
        body.push(`${n}... ${state.sanList[i++]}`);
        n++;
      }
      while (i < state.sanList.length) {
        const w = state.sanList[i++];
        const b = i < state.sanList.length ? " " + state.sanList[i++] : "";
        body.push(`${n}. ${w}${b}`);
        n++;
      }
      body.push(result);
      return header.join("\n") + "\n\n" + body.join(" ");
    }

    /* =========================================================================
       8. ZAHRÁNÍ TAHU, ANIMACE A PRŮBĚH PARTIE
       ========================================================================= */
    function animateAndApplyMove(moveInt, afterCb) {
      const token = ++state.animToken;
      state.animating = true;
      const from = uiEngine.mFrom(moveInt);
      const to = uiEngine.mTo(moveInt);
      const fr = uiEngine.rankOf(from), fc = uiEngine.fileOf(from);
      const tr = uiEngine.rankOf(to), tc = uiEngine.fileOf(to);
      const pieceCode = uiEngine.getPieceAt(fr, fc);
      const key = CODE_TO_KEY[pieceCode];
      const reduceMotion = window.matchMedia("(prefers-reduced-motion: reduce)").matches;
      const moveDuration = reduceMotion ? 1 : 230;

      const frameRect = dom.boardFrame.getBoundingClientRect();
      const sqSize = frameRect.width / 8;
      const [fdr, fdc] = boardToDisplayRC(fr, fc);
      const [tdr, tdc] = boardToDisplayRC(tr, tc);

      const fromCell = getSquareEl(fr, fc);
      const origWrap = fromCell ? fromCell.querySelector(".piece-wrap") : null;
      if (origWrap) origWrap.classList.add("hidden-temp");

      const captureSq = (moveInt & uiEngine.FLAG_EP)
        ? to + (uiEngine.getSide() === "w" ? 16 : -16)
        : to;
      const captureR = uiEngine.rankOf(captureSq);
      const captureC = uiEngine.fileOf(captureSq);
      const captureCell = getSquareEl(captureR, captureC);
      const capturedWrap = uiEngine.mCap(moveInt) && captureCell
        ? captureCell.querySelector(".piece-wrap")
        : null;
      if (capturedWrap && typeof capturedWrap.animate === "function") {
        capturedWrap.animate(
          [
            { opacity: 1, transform: "scale(1)" },
            { opacity: 0, transform: "scale(0.5)" },
          ],
          {
            duration: reduceMotion ? 1 : 220,
            easing: "cubic-bezier(0.22, 1, 0.36, 1)",
          }
        );
      }

      const ghost = document.createElement("div");
      ghost.className = "floating-piece";
      ghost.style.width = `${sqSize * 0.88}px`;
      ghost.style.height = `${sqSize * 0.88}px`;
      ghost.style.left = `${sqSize * 0.06}px`;
      ghost.style.top = `${sqSize * 0.06}px`;
      ghost.innerHTML = PIECE_SVGS[key];
      const startX = fdc * sqSize;
      const startY = fdr * sqSize;
      const endX = tdc * sqSize;
      const endY = tdr * sqSize;
      ghost.style.transform = `translate3d(${startX}px, ${startY}px, 0)`;
      dom.overlayLayer.appendChild(ghost);

      requestAnimationFrame(() => {
        ghost.style.transition = `transform ${moveDuration}ms cubic-bezier(0.22, 1, 0.36, 1)`;
        ghost.style.transform = `translate3d(${endX}px, ${endY}px, 0)`;
      });

      setTimeout(() => {
        ghost.remove();
        if (token !== state.animToken) return;
        state.animating = false;
        executeMoveObject(moveInt);
        if (afterCb) afterCb();
      }, moveDuration + 10);
    }

    function executeMoveObject(moveInt) {
      const san = uiEngine.moveToSan(moveInt, true);
      const uci = uiEngine.moveToUci(moveInt);
      const isCap = uiEngine.mCap(moveInt) !== 0;
      const isCastle = (moveInt & uiEngine.FLAG_CASTLE) !== 0;
      const movingSide = uiEngine.getSide();
      if (
        state.mode === "pvp" ||
        (state.mode === "pvai" && movingSide === state.playerColor)
      ) {
        recordAdaptiveMove(movingSide, uci);
      }

      uiEngine.makeMove(moveInt);
      state.movesUci.push(uci);
      state.sanList.push(san);
      state.lastMoveUci = uci;
      state.selectedSq = -1;
      state.legalForSelected = [];
      clearHintOptions();

      const staticEval = uiEngine.evaluate();
      state.whiteEval = uiEngine.getSide() === "w" ? staticEval : -staticEval;
      resetTelemetry();
      updateEvalBar(state.whiteEval);
      if (dom.statEval) dom.statEval.textContent = formatEval(state.whiteEval);

      state.gameStatus = uiEngine.getGameStatus();
      buildBoard();
      renderMovesList();
      updateStatusUI();

      if (state.gameStatus.state !== "ongoing") {
        playSound("gameover");
        showGameOverModal();
      } else if (uiEngine.isInCheck(uiEngine.getSide())) {
        playSound("check");
      } else if (isCastle) {
        playSound("castle");
      } else if (isCap) {
        playSound("capture");
      } else {
        playSound("move");
      }

      dom.btnUndo.disabled = analysis.active || state.movesUci.length === 0;
    }

    function showGameOverModal() {
      if (state.modalDismissed) return;
      const st = state.gameStatus;
      if (st.state === "checkmate") {
        dom.gameoverIcon.textContent = st.winner === "w" ? "♔" : "♚";
        dom.gameoverTitle.textContent = "Šachmat!";
        dom.gameoverDesc.textContent = `Vyhrál ${st.winner === "w" ? "bílý" : "černý"}.`;
      } else if (st.state === "stalemate") {
        dom.gameoverIcon.textContent = "½";
        dom.gameoverTitle.textContent = "Pat — remíza";
        dom.gameoverDesc.textContent = "Hráč na tahu nemá žádný legální tah.";
      } else if (st.state === "draw_50") {
        dom.gameoverIcon.textContent = "½";
        dom.gameoverTitle.textContent = "Remíza (50 tahů)";
        dom.gameoverDesc.textContent = "Bylo dosaženo 100 půltahů bez braní či tahu pěšcem.";
      } else if (st.state === "draw_material") {
        dom.gameoverIcon.textContent = "½";
        dom.gameoverTitle.textContent = "Remíza";
        dom.gameoverDesc.textContent = "Na šachovnici není dostatek materiálu pro mat.";
      } else {
        dom.gameoverIcon.textContent = "½";
        dom.gameoverTitle.textContent = "Remíza opakováním";
        dom.gameoverDesc.textContent = "Stejná pozice se opakovala třikrát.";
      }
      dom.btnGoAnalyze.classList.toggle("hidden", state.movesUci.length === 0);
      dom.gameoverModal.classList.remove("hidden");
    }

    function trySelectSquare(sq) {
      if (!isHumanTurn() || state.thinking || state.animating) return;
      const r = uiEngine.rankOf(sq);
      const c = uiEngine.fileOf(sq);
      const p = uiEngine.getPieceAt(r, c);
      const sideBit = uiEngine.getSide() === "w" ? uiEngine.WHITE : uiEngine.BLACK;

      if (p && (p & 8) === sideBit) {
        const allLegal = uiEngine.generateLegalMovesList();
        state.selectedSq = sq;
        state.legalForSelected = allLegal.filter((m) => uiEngine.mFrom(m) === sq);
        buildBoard();
      } else {
        state.selectedSq = -1;
        state.legalForSelected = [];
        buildBoard();
      }
    }

    function attemptMove(fromSq, toSq) {
      if (!isHumanTurn() || state.thinking || state.animating) return false;
      const allLegal = uiEngine.generateLegalMovesList();
      const matches = allLegal.filter((m) => uiEngine.mFrom(m) === fromSq && uiEngine.mTo(m) === toSq);
      if (matches.length === 0) return false;

      if (matches.length > 1 && uiEngine.mPromo(matches[0]) !== 0) {
        openPromotionModal(matches);
        return true;
      }

      executeMoveObject(matches[0]);
      maybeTriggerAi();
      return true;
    }

    function openPromotionModal(promoMoves) {
      state.pendingPromo = promoMoves;
      const colorPrefix = uiEngine.getSide();
      const map = { 5: "Q", 4: "R", 3: "B", 2: "N" };
      dom.promoChoices.innerHTML = "";
      [5, 4, 3, 2].forEach((pt) => {
        const m = promoMoves.find((mv) => uiEngine.mPromo(mv) === pt);
        if (!m) return;
        const btn = document.createElement("button");
        btn.type = "button";
        btn.className = "promo-btn";
        btn.innerHTML = PIECE_SVGS[colorPrefix + map[pt]];
        btn.addEventListener("click", () => {
          dom.promoModal.classList.add("hidden");
          state.pendingPromo = null;
          executeMoveObject(m);
          maybeTriggerAi();
        });
        dom.promoChoices.appendChild(btn);
      });
      dom.promoModal.classList.remove("hidden");
    }

    /* =========================================================================
       9. OVLÁDÁNÍ ŠACHOVNICE: KLIKÁNÍ + PLYNULÉ TAHÁNÍ MYŠÍ I PRSTEM
       ========================================================================= */
    let dragInfo = null;

    dom.boardFrame.addEventListener("pointerdown", (ev) => {
      if (ev.button !== 0 && ev.pointerType === "mouse") return;
      if (analysis.active) return;
      if (state.pendingPromo || !dom.gameoverModal.classList.contains("hidden")) return;
      if (!isHumanTurn() || state.thinking || state.animating) return;

      const targetSqEl = ev.target.closest(".square");
      if (!targetSqEl) return;
      const sq = parseInt(targetSqEl.dataset.sq, 10);
      const r = uiEngine.rankOf(sq);
      const c = uiEngine.fileOf(sq);
      const piece = uiEngine.getPieceAt(r, c);
      const sideBit = uiEngine.getSide() === "w" ? uiEngine.WHITE : uiEngine.BLACK;

      // Pokud už je vybrána figura a hráč klikne na legální cílové pole
      if (state.selectedSq !== -1 && state.legalForSelected.some((m) => uiEngine.mTo(m) === sq)) {
        if (attemptMove(state.selectedSq, sq)) return;
      }

      if (piece && (piece & 8) === sideBit) {
        const frameRect = dom.boardFrame.getBoundingClientRect();
        const sqSize = frameRect.width / 8;
        const pWrap = targetSqEl.querySelector(".piece-wrap");

        const allLegal = uiEngine.generateLegalMovesList();
        const legal = allLegal.filter((m) => uiEngine.mFrom(m) === sq);

        dragInfo = {
          pointerId: ev.pointerId,
          fromSq: sq,
          startX: ev.clientX,
          startY: ev.clientY,
          dragging: false,
          pieceKey: CODE_TO_KEY[piece],
          sqSize,
          frameRect,
          ghost: null,
          origWrap: pWrap,
          legal,
          lastHoverEl: null,
        };

        try { dom.boardFrame.setPointerCapture(ev.pointerId); } catch (err) {}
      } else {
        state.selectedSq = -1;
        state.legalForSelected = [];
        buildBoard();
      }
    });

    dom.boardFrame.addEventListener("pointermove", (ev) => {
      if (!dragInfo || ev.pointerId !== dragInfo.pointerId) return;
      const dist = Math.hypot(ev.clientX - dragInfo.startX, ev.clientY - dragInfo.startY);

      if (!dragInfo.dragging && dist > 6) {
        dragInfo.dragging = true;
        state.selectedSq = dragInfo.fromSq;
        state.legalForSelected = dragInfo.legal;
        buildBoard();

        const fr = uiEngine.rankOf(dragInfo.fromSq);
        const fc = uiEngine.fileOf(dragInfo.fromSq);
        const origCell = getSquareEl(fr, fc);
        const origWrap = origCell ? origCell.querySelector(".piece-wrap") : null;
        if (origWrap) origWrap.classList.add("hidden-temp");
        dragInfo.origWrap = origWrap;

        const ghost = document.createElement("div");
        ghost.className = "floating-piece";
        ghost.style.width = `${dragInfo.sqSize * 1.02}px`;
        ghost.style.height = `${dragInfo.sqSize * 1.02}px`;
        ghost.innerHTML = PIECE_SVGS[dragInfo.pieceKey];
        dom.overlayLayer.appendChild(ghost);
        dragInfo.ghost = ghost;
      }

      if (dragInfo.dragging && dragInfo.ghost) {
        const rect = dom.boardFrame.getBoundingClientRect();
        const x = ev.clientX - rect.left - dragInfo.sqSize * 0.51;
        const y = ev.clientY - rect.top - dragInfo.sqSize * 0.51;
        dragInfo.ghost.style.transform = `translate3d(${x}px, ${y}px, 0)`;

        const dc = Math.floor((ev.clientX - rect.left) / (rect.width / 8));
        const dr = Math.floor((ev.clientY - rect.top) / (rect.height / 8));
        if (dragInfo.lastHoverEl) dragInfo.lastHoverEl.classList.remove("drag-over");
        if (dr >= 0 && dr < 8 && dc >= 0 && dc < 8) {
          const [tr, tc] = displayToBoardRC(dr, dc);
          const hoverEl = getSquareEl(tr, tc);
          if (hoverEl) {
            hoverEl.classList.add("drag-over");
            dragInfo.lastHoverEl = hoverEl;
          }
        }
      }
    });

    function finishDrag(ev) {
      if (!dragInfo || ev.pointerId !== dragInfo.pointerId) return;
      const info = dragInfo;
      dragInfo = null;
      if (info.lastHoverEl) info.lastHoverEl.classList.remove("drag-over");
      if (info.ghost) info.ghost.remove();

      try { dom.boardFrame.releasePointerCapture(ev.pointerId); } catch (err) {}

      if (info.dragging) {
        const rect = dom.boardFrame.getBoundingClientRect();
        const dc = Math.floor((ev.clientX - rect.left) / (rect.width / 8));
        const dr = Math.floor((ev.clientY - rect.top) / (rect.height / 8));
        if (dr >= 0 && dr < 8 && dc >= 0 && dc < 8) {
          const [tr, tc] = displayToBoardRC(dr, dc);
          const toSq = uiEngine.sq0x88(tr, tc);
          if (toSq !== info.fromSq && attemptMove(info.fromSq, toSq)) {
            return;
          }
        }
        buildBoard();
      } else {
        if (state.selectedSq === info.fromSq) {
          state.selectedSq = -1;
          state.legalForSelected = [];
          buildBoard();
        } else {
          trySelectSquare(info.fromSq);
        }
      }
    }

    dom.boardFrame.addEventListener("pointerup", finishDrag);
    dom.boardFrame.addEventListener("pointercancel", finishDrag);

    /* =========================================================================
       10. ANALÝZA PARTIE (vyhodnocení tahů, přesnost, graf, trenér)
       ========================================================================= */
    function scoreToWinProb(scoreWhite) {
      if (Math.abs(scoreWhite) >= uiEngine.MATE_THRESHOLD) {
        return scoreWhite > 0 ? 100 : 0;
      }
      return 100 / (1 + Math.exp(-scoreWhite / 260));
    }

    function clampScoreForAcpl(scoreWhite) {
      if (scoreWhite >= uiEngine.MATE_THRESHOLD) return 1000;
      if (scoreWhite <= -uiEngine.MATE_THRESHOLD) return -1000;
      return Math.max(-1000, Math.min(1000, scoreWhite));
    }

    function classifyMove(winLoss, cpLoss, isBest, isBook) {
      if (isBook) return "book";
      if (isBest || cpLoss <= 5) return "best";
      if (winLoss <= 2.2 && cpLoss <= 25) return "excellent";
      if (winLoss <= 5.2 && cpLoss <= 55) return "good";
      if (winLoss <= 10.5 && cpLoss <= 115) return "inaccuracy";
      if (winLoss <= 20.0 && cpLoss <= 240) return "mistake";
      return "blunder";
    }

    function buildCoachComment(mv) {
      const sideLabel = mv.side === "w" ? "Bílý" : "Černý";
      const playedSan = mv.san;
      const bestSan = mv.bestBeforeSan || playedSan;

      if (mv.cls === "book") {
        return `Teoretický tah ze zahajovací knihy (${playedSan}). Výborný základ pro další vývoj.`;
      }
      if (mv.cls === "best") {
        if (Math.abs(mv.evalAfter) >= uiEngine.MATE_THRESHOLD) {
          return `${sideLabel} zahrál přesný nejlepší tah ${playedSan} vedoucí k vynucenému matu!`;
        }
        return `${sideLabel} našel nejlepší tah podle enginu (${playedSan}). Drží maximální možnou pozici.`;
      }
      if (mv.cls === "excellent") {
        return `Velmi silný tah ${playedSan} — prakticky stejně kvalitní jako engine volba (${bestSan}).`;
      }
      if (mv.cls === "good") {
        return `Solidní tah ${playedSan}. Mírně přesnější bylo ${bestSan}, ale pozice zůstává v pořádku.`;
      }
      if (mv.cls === "inaccuracy") {
        return `Drobná nepřesnost (${playedSan}), ztráta přibližně ${(mv.cpLoss / 100).toFixed(2)} pěšce. Přesnější bylo ${bestSan}.`;
      }
      if (mv.cls === "mistake") {
        return `Chyba! Tah ${playedSan} ztrácí zhruba ${(mv.cpLoss / 100).toFixed(2)} pěšce z výhody. Mnohem lepší volbou bylo ${bestSan}.`;
      }
      // Blunder
      if (Math.abs(mv.evalBefore) < uiEngine.MATE_THRESHOLD && Math.abs(mv.evalAfter) >= uiEngine.MATE_THRESHOLD) {
        const losing = (mv.side === "w" && mv.evalAfter < 0) || (mv.side === "b" && mv.evalAfter > 0);
        if (losing) {
          return `Hrubá chyba! ${playedSan} umožňuje soupeři vynucený mat. Bylo nutné hrát ${bestSan}.`;
        }
      }
      return `Hrubá chyba! ${playedSan} dramaticky obrací hodnocení (ztráta ${(mv.cpLoss / 100).toFixed(2)} pěšce). Správně mělo přijít ${bestSan}.`;
    }

    function terminateAnalysisWorker() {
      if (analysis.worker) {
        try { analysis.worker.terminate(); } catch (err) {}
        analysis.worker = null;
      }
    }

    function computeAnalysisResults() {
      const n = state.movesUci.length;
      const moves = [];
      const stats = {
        w: { accs: [], cpLosses: [], counts: { book: 0, best: 0, excellent: 0, good: 0, inaccuracy: 0, mistake: 0, blunder: 0 } },
        b: { accs: [], cpLosses: [], counts: { book: 0, best: 0, excellent: 0, good: 0, inaccuracy: 0, mistake: 0, blunder: 0 } },
      };

      let worstMove = null;

      for (let i = 0; i < n; i++) {
        const before = analysis.positions[i];
        const after = analysis.positions[i + 1];
        if (!before || !after) continue;

        const side = before.side;
        const playedUci = state.movesUci[i];
        const isBook = Array.isArray(before.bookMoves) && before.bookMoves.includes(playedUci);
        const isBest = before.bestMoveUci === playedUci;

        const winBeforeWhite = scoreToWinProb(before.scoreWhite);
        const winAfterWhite = scoreToWinProb(after.scoreWhite);
        const winBeforeSide = side === "w" ? winBeforeWhite : 100 - winBeforeWhite;
        const winAfterSide = side === "w" ? winAfterWhite : 100 - winAfterWhite;
        const winLoss = Math.max(0, winBeforeSide - winAfterSide);

        const cpBeforeSide = side === "w" ? clampScoreForAcpl(before.scoreWhite) : -clampScoreForAcpl(before.scoreWhite);
        const cpAfterSide = side === "w" ? clampScoreForAcpl(after.scoreWhite) : -clampScoreForAcpl(after.scoreWhite);
        const cpLoss = isBest ? 0 : Math.max(0, cpBeforeSide - cpAfterSide);

        const cls = classifyMove(winLoss, cpLoss, isBest, isBook);

        // Vzorec přesnosti tahu (podobný Lichess modelu)
        const moveAcc = isBook || isBest
          ? 100
          : Math.max(0, Math.min(100, 103.1668 * Math.exp(-0.04354 * winLoss) - 3.1669));

        const st = stats[side];
        st.counts[cls]++;
        if (!isBook) {
          st.accs.push(moveAcc);
          st.cpLosses.push(Math.min(cpLoss, 800));
        }

        const bestBeforeSan = before.bestMoveUci
          ? formatSingleMoveSanAtPly(before.bestMoveUci, i)
          : null;

        const mvObj = {
          index: i,
          ply: i + 1,
          side,
          san: state.sanList[i],
          playedUci,
          evalBefore: before.scoreWhite,
          evalAfter: after.scoreWhite,
          winLoss,
          cpLoss,
          cls,
          accuracy: moveAcc,
          bestBeforeUci: before.bestMoveUci,
          bestBeforeSan,
          pvBeforeUci: before.pvUci || [],
          bestAfterUci: after.bestMoveUci,
          pvAfterUci: after.pvUci || [],
        };
        mvObj.comment = buildCoachComment(mvObj);
        moves.push(mvObj);

        if (!isBook && (!worstMove || mvObj.winLoss > worstMove.winLoss)) {
          worstMove = mvObj;
        }
      }

      const avg = (arr) => arr.length ? arr.reduce((a, b) => a + b, 0) / arr.length : null;
      analysis.moves = moves;
      analysis.summary = {
        w: {
          acc: avg(stats.w.accs),
          acpl: avg(stats.w.cpLosses),
          counts: stats.w.counts,
        },
        b: {
          acc: avg(stats.b.accs),
          acpl: avg(stats.b.cpLosses),
          counts: stats.b.counts,
        },
        worstMove,
      };
    }

    function renderAnalysisCounts(container, counts) {
      const keys = ["best", "excellent", "good", "inaccuracy", "mistake", "blunder", "book"];
      const chips = [];
      for (const k of keys) {
        if (!counts[k]) continue;
        const meta = MOVE_CLASSES[k];
        chips.push(
          `<span class="inline-flex items-center gap-0.5 px-1.5 py-0.5 rounded bg-[#23201c] border border-[#342f29]" title="${meta.label}">
            <span class="font-extrabold" style="color:${meta.bg}">${meta.symbol}</span>
            <span class="text-[#dcd5c9]">${counts[k]}</span>
          </span>`
        );
      }
      container.innerHTML = chips.join("") || `<span class="text-[#7e776a]">—</span>`;
    }

    function renderAnalysisSummaryUI() {
      const wName = state.mode === "pvai" && state.playerColor === "b" ? "Bílý (AI)" : (state.mode === "pvai" ? "Bílý (Ty)" : "Bílý");
      const bName = state.mode === "pvai" && state.playerColor === "w" ? "Černý (AI)" : (state.mode === "pvai" ? "Černý (Ty)" : "Černý");
      dom.anWhiteLabel.textContent = wName;
      dom.anBlackLabel.textContent = bName;

      if (!analysis.summary) return;
      const { w, b, worstMove } = analysis.summary;

      const colorForAcc = (val) => {
        if (val === null) return "#6b6357";
        if (val >= 88) return "#8fc556";
        if (val >= 72) return "#c7d457";
        if (val >= 55) return "#f2c94c";
        return "#e05b52";
      };

      dom.anWhiteAcc.textContent = w.acc !== null ? w.acc.toFixed(1).replace(".", ",") + " %" : "—";
      dom.anWhiteAccBar.style.width = (w.acc !== null ? Math.round(w.acc) : 0) + "%";
      dom.anWhiteAccBar.style.backgroundColor = colorForAcc(w.acc);
      dom.anWhiteAcpl.textContent = w.acpl !== null ? Math.round(w.acpl) + " cp" : "— cp";
      renderAnalysisCounts(dom.anWhiteCounts, w.counts);

      dom.anBlackAcc.textContent = b.acc !== null ? b.acc.toFixed(1).replace(".", ",") + " %" : "—";
      dom.anBlackAccBar.style.width = (b.acc !== null ? Math.round(b.acc) : 0) + "%";
      dom.anBlackAccBar.style.backgroundColor = colorForAcc(b.acc);
      dom.anBlackAcpl.textContent = b.acpl !== null ? Math.round(b.acpl) + " cp" : "— cp";
      renderAnalysisCounts(dom.anBlackCounts, b.counts);

      if (!analysis.running && state.movesUci.length > 0) {
        dom.anSummaryBanner.classList.remove("hidden");
        const totalErrors =
          w.counts.mistake + w.counts.blunder + b.counts.mistake + b.counts.blunder;
        if (worstMove && (worstMove.cls === "blunder" || worstMove.cls === "mistake" || worstMove.cls === "inaccuracy")) {
          const moveNo = Math.floor(worstMove.index / 2) + 1;
          const dot = worstMove.side === "w" ? "." : "...";
          dom.anSummaryText.textContent = `Celkem ${totalErrors} větších chyb. Největší zlom: ${moveNo}${dot} ${worstMove.san} (${MOVE_CLASSES[worstMove.cls].label}).`;
          dom.anJumpWorst.classList.remove("hidden");
        } else {
          dom.anSummaryText.textContent = "Skvělá partie bez výrazných chyb na obou stranách!";
          dom.anJumpWorst.classList.add("hidden");
        }
      } else {
        dom.anSummaryBanner.classList.add("hidden");
      }
    }

    function renderAnalysisGraph() {
      const svg = dom.anGraphSvg;
      const n = state.movesUci.length;
      if (n === 0 || !analysis.positions.length) {
        svg.innerHTML = "";
        return;
      }

      const W = 400;
      const H = 100;
      const pts = [];
      for (let i = 0; i <= n; i++) {
        const pos = analysis.positions[i];
        if (!pos) continue;
        const x = n > 0 ? (i / n) * W : W / 2;
        const wp = scoreToWinProb(pos.scoreWhite);
        const y = H - (wp / 100) * H;
        pts.push({ i, x, y });
      }

      if (pts.length === 0) {
        svg.innerHTML = "";
        return;
      }

      const linePath = pts.map((p, idx) => `${idx === 0 ? "M" : "L"}${p.x.toFixed(1)},${p.y.toFixed(1)}`).join(" ");
      const lastPt = pts[pts.length - 1];
      const firstPt = pts[0];
      const areaPath = `${linePath} L${lastPt.x.toFixed(1)},${H} L${firstPt.x.toFixed(1)},${H} Z`;

      // Tečky pro chyby a hrubé chyby
      let markers = "";
      for (let i = 0; i < analysis.moves.length; i++) {
        const mv = analysis.moves[i];
        if (!mv || (mv.cls !== "mistake" && mv.cls !== "blunder")) continue;
        const pt = pts.find((p) => p.i === i + 1);
        if (!pt) continue;
        markers += `<circle cx="${pt.x.toFixed(1)}" cy="${pt.y.toFixed(1)}" r="${mv.cls === "blunder" ? 3.5 : 2.6}" fill="${MOVE_CLASSES[mv.cls].bg}" stroke="#141310" stroke-width="1"/>`;
      }

      const curX = n > 0 ? (analysis.cursor / n) * W : 0;
      const curPt = pts.find((p) => p.i === analysis.cursor);

      svg.innerHTML = `
        <rect x="0" y="0" width="${W}" height="${H}" fill="#24201c"/>
        <path d="${areaPath}" fill="#f1ece2" opacity="0.92"/>
        <line x1="0" y1="${H / 2}" x2="${W}" y2="${H / 2}" stroke="#8f8678" stroke-width="1" stroke-dasharray="4 3" opacity="0.7"/>
        <path d="${linePath}" fill="none" stroke="#52a4e8" stroke-width="2" stroke-linejoin="round"/>
        ${markers}
        <line x1="${curX.toFixed(1)}" y1="0" x2="${curX.toFixed(1)}" y2="${H}" stroke="#f5b841" stroke-width="2"/>
        ${curPt ? `<circle cx="${curPt.x.toFixed(1)}" cy="${curPt.y.toFixed(1)}" r="4.2" fill="#f5b841" stroke="#141310" stroke-width="1.5"/>` : ""}
      `;
    }

    function renderAnalysisMovesList() {
      if (state.movesUci.length === 0) {
        dom.anMovesList.innerHTML = `<div class="text-[#7e776a] italic text-center py-8">V této partii nejsou žádné tahy k rozboru.</div>`;
        return;
      }

      const startSide = state.startFen.split(" ")[1] === "b" ? "b" : "w";
      const baseNum = parseInt(state.startFen.split(" ")[5], 10) || 1;
      const onlyErrors = analysis.filterErrors;
      const errorSet = new Set(["inaccuracy", "mistake", "blunder"]);

      const renderMoveBtn = (plyIdx) => {
        const mv = analysis.moves[plyIdx];
        const san = state.sanList[plyIdx] || "";
        const isActive = analysis.cursor === plyIdx + 1;
        const meta = mv ? MOVE_CLASSES[mv.cls] : null;
        const badgeHtml = meta
          ? `<span class="analysis-badge-mini" style="background:${meta.bg};color:${meta.fg}" title="${meta.label}">${meta.symbol}</span>`
          : `<span class="text-[10px] text-[#6d665b]">…</span>`;
        return `<button type="button" data-ply="${plyIdx + 1}" class="analysis-move-btn ${isActive ? "active" : ""}">
          <span class="truncate font-semibold">${san}</span>
          ${badgeHtml}
        </button>`;
      };

      let rowsHtml = "";
      let idx = 0;
      let moveNum = baseNum;
      let shownRows = 0;

      if (startSide === "b") {
        const bMv = analysis.moves[idx];
        if (!onlyErrors || (bMv && errorSet.has(bMv.cls))) {
          rowsHtml += `<div class="grid grid-cols-[30px_1fr_1fr] items-center gap-1 border-b border-[#221f1b] py-0.5">
            <span class="text-[#8a8275] pl-1">${moveNum}.</span>
            <span class="text-[#6d665b] px-2">…</span>
            ${renderMoveBtn(idx)}
          </div>`;
          shownRows++;
        }
        idx++;
        moveNum++;
      }

      while (idx < state.sanList.length) {
        const wIdx = idx++;
        const bIdx = idx < state.sanList.length ? idx++ : -1;
        const wMv = analysis.moves[wIdx];
        const bMv = bIdx !== -1 ? analysis.moves[bIdx] : null;
        const wMatch = !onlyErrors || (wMv && errorSet.has(wMv.cls));
        const bMatch = !onlyErrors || (bMv && errorSet.has(bMv.cls));

        if (wMatch || bMatch) {
          rowsHtml += `<div class="grid grid-cols-[30px_1fr_1fr] items-center gap-1 border-b border-[#221f1b] py-0.5">
            <span class="text-[#8a8275] pl-1">${moveNum}.</span>
            ${wMatch ? renderMoveBtn(wIdx) : `<span class="text-[#5e584e] px-2">—</span>`}
            ${bIdx !== -1 ? (bMatch ? renderMoveBtn(bIdx) : `<span class="text-[#5e584e] px-2">—</span>`) : `<span></span>`}
          </div>`;
          shownRows++;
        }
        moveNum++;
      }

      if (shownRows === 0) {
        dom.anMovesList.innerHTML = `<div class="text-[#9e9689] text-center py-6">${analysis.running ? "Hledám chyby…" : "Žádné nepřesnosti ani chyby v této partii!"}</div>`;
        return;
      }

      dom.anMovesList.innerHTML = rowsHtml;
      dom.anMovesList.querySelectorAll(".analysis-move-btn").forEach((btn) => {
        btn.addEventListener("click", () => {
          goToAnalysisCursor(parseInt(btn.dataset.ply, 10));
        });
      });

      const activeBtn = dom.anMovesList.querySelector(".analysis-move-btn.active");
      if (activeBtn) {
        activeBtn.scrollIntoView({ block: "nearest" });
      }
    }

    function renderAnalysisCoachCard() {
      const curPos = analysis.positions[analysis.cursor];
      if (curPos) {
        dom.anGraphEval.textContent = formatEval(curPos.scoreWhite);
      } else {
        dom.anGraphEval.textContent = "—";
      }

      if (analysis.cursor === 0) {
        dom.anCoachBadge.textContent = "0";
        dom.anCoachBadge.style.backgroundColor = "#35302a";
        dom.anCoachBadge.style.color = "#f0eae0";
        dom.anCoachMove.textContent = "Startovní pozice";
        dom.anCoachDelta.textContent = curPos ? formatEval(curPos.scoreWhite) : "—";
        dom.anCoachText.textContent = analysis.running
          ? "Engine vyhodnocuje jednotlivé tahy partie…"
          : "Použij šipky ← / →, klikni do grafu nebo vyber konkrétní tah ze seznamu.";
        if (curPos && curPos.bestMoveUci) {
          dom.anCoachBestRow.classList.remove("hidden");
          dom.anCoachBest.textContent = formatSingleMoveSanAtPly(curPos.bestMoveUci, 0);
          dom.anCoachPv.textContent = formatPvAsSanFromPly(curPos.pvUci, 0, 8);
        } else {
          dom.anCoachBestRow.classList.add("hidden");
        }
        return;
      }

      const mv = analysis.moves[analysis.cursor - 1];
      const moveNo = Math.floor((analysis.cursor - 1) / 2) + 1;
      const sideDot = (state.startFen.split(" ")[1] === "b" ? analysis.cursor % 2 === 1 : analysis.cursor % 2 === 0) ? "..." : ".";

      if (!mv) {
        dom.anCoachBadge.textContent = "…";
        dom.anCoachBadge.style.backgroundColor = "#35302a";
        dom.anCoachBadge.style.color = "#d6cfc2";
        dom.anCoachMove.textContent = `${moveNo}${sideDot} ${state.sanList[analysis.cursor - 1]}`;
        dom.anCoachDelta.textContent = "počítám…";
        dom.anCoachText.textContent = "Tento tah se ještě vyhodnocuje enginem…";
        dom.anCoachBestRow.classList.add("hidden");
        return;
      }

      const meta = MOVE_CLASSES[mv.cls];
      dom.anCoachBadge.textContent = meta.symbol;
      dom.anCoachBadge.style.backgroundColor = meta.bg;
      dom.anCoachBadge.style.color = meta.fg;
      dom.anCoachMove.textContent = `${Math.floor(mv.index / 2) + 1}${mv.side === "w" ? "." : "..."} ${mv.san} • ${meta.label}`;
      dom.anCoachDelta.textContent = `${formatEval(mv.evalBefore)} → ${formatEval(mv.evalAfter)}`;
      dom.anCoachText.textContent = mv.comment;

      if (mv.bestBeforeUci && mv.bestBeforeUci !== mv.playedUci && mv.cls !== "book" && mv.cls !== "best") {
        dom.anCoachBestRow.classList.remove("hidden");
        dom.anCoachBest.textContent = mv.bestBeforeSan || mv.bestBeforeUci;
        dom.anCoachPv.textContent = "Varianta: " + formatPvAsSanFromPly(mv.pvBeforeUci, mv.index, 7);
      } else if (mv.pvAfterUci && mv.pvAfterUci.length > 0) {
        dom.anCoachBestRow.classList.remove("hidden");
        dom.anCoachBest.textContent = formatSingleMoveSanAtPly(mv.bestAfterUci, mv.index + 1);
        dom.anCoachPv.textContent = "Pokračování: " + formatPvAsSanFromPly(mv.pvAfterUci, mv.index + 1, 7);
      } else {
        dom.anCoachBestRow.classList.add("hidden");
      }
    }

    function goToAnalysisCursor(ply) {
      const clamped = Math.max(0, Math.min(state.movesUci.length, ply));
      analysis.cursor = clamped;

      reviewEngine.loadFen(state.startFen);
      for (let i = 0; i < clamped; i++) {
        reviewEngine.playUciMove(state.movesUci[i]);
      }

      dom.anNavCounter.textContent = `${clamped} / ${state.movesUci.length}`;
      dom.anNavFirst.disabled = clamped === 0;
      dom.anNavPrev.disabled = clamped === 0;
      dom.anNavNext.disabled = clamped >= state.movesUci.length;
      dom.anNavLast.disabled = clamped >= state.movesUci.length;

      const curPos = analysis.positions[clamped];
      if (curPos) {
        updateEvalBar(curPos.scoreWhite);
      }

      buildBoard();
      renderAnalysisGraph();
      renderAnalysisCoachCard();
      renderAnalysisMovesList();
      updateStatusUI();
    }

    function getCurrentGameKey() {
      return `${analysis.depth}|${state.startFen}|${state.movesUci.join(",")}`;
    }

    function runGameAnalysis(forceRecalc = false) {
      if (state.movesUci.length === 0) {
        dom.anProgressText.textContent = "Nejprve odehraj alespoň jeden tah.";
        dom.anProgressPct.textContent = "0 %";
        dom.anProgressBar.style.width = "0%";
        return;
      }

      const key = getCurrentGameKey();
      if (!forceRecalc && analysis.gameKey === key && analysis.positions.length === state.movesUci.length + 1 && !analysis.running) {
        computeAnalysisResults();
        renderAnalysisSummaryUI();
        goToAnalysisCursor(analysis.cursor);
        return;
      }

      terminateAnalysisWorker();
      const reqId = ++analysis.reqId;
      analysis.running = true;
      analysis.gameKey = key;
      analysis.totalCount = state.movesUci.length + 1;
      analysis.doneCount = 0;
      analysis.positions = new Array(analysis.totalCount).fill(null);
      analysis.moves = new Array(state.movesUci.length).fill(null);
      analysis.summary = null;

      dom.btnAnRun.disabled = true;
      dom.anProgressText.textContent = `Analyzuji 0 / ${analysis.totalCount} pozic…`;
      dom.anProgressPct.textContent = "0 %";
      dom.anProgressBar.style.width = "3%";
      renderAnalysisSummaryUI();
      renderAnalysisCoachCard();
      renderAnalysisMovesList();
      renderAnalysisGraph();

      const timeLimitPerPos = analysis.depth >= 8 ? 2200 : analysis.depth >= 6 ? 1200 : 600;

      const onPosDone = (index, data) => {
        if (reqId !== analysis.reqId || !analysis.active) return;
        analysis.positions[index] = data;
        analysis.doneCount++;

        const pct = Math.round((analysis.doneCount / analysis.totalCount) * 100);
        dom.anProgressPct.textContent = `${pct} %`;
        dom.anProgressBar.style.width = `${pct}%`;

        computeAnalysisResults();

        if (analysis.doneCount < analysis.totalCount) {
          dom.anProgressText.textContent = `Analyzuji ${analysis.doneCount} / ${analysis.totalCount} pozic…`;
          if (analysis.doneCount % 2 === 0 || index === analysis.cursor) {
            renderAnalysisSummaryUI();
            renderAnalysisGraph();
            renderAnalysisMovesList();
            renderAnalysisCoachCard();
            if (index === analysis.cursor) {
              updateEvalBar(data.scoreWhite);
              drawArrows();
            }
          }
          sendNext(analysis.doneCount);
        } else {
          analysis.running = false;
          dom.btnAnRun.disabled = false;
          dom.anProgressText.textContent = "Analýza dokončena.";
          terminateAnalysisWorker();
          renderAnalysisSummaryUI();
          goToAnalysisCursor(analysis.cursor);
          showToast("Analýza partie je hotová!");
        }
      };

      const runFallbackIndex = (index) => {
        setTimeout(() => {
          if (reqId !== analysis.reqId || !analysis.active) return;
          const eng = createChessEngine();
          eng.loadFen(state.startFen);
          for (let i = 0; i < index; i++) eng.playUciMove(state.movesUci[i]);
          const st = eng.getGameStatus();
          const bookMoves = eng.getBookMoves();
          if (st.state !== "ongoing") {
            const terminalScore = st.state === "checkmate"
              ? (st.winner === "w" ? eng.MATE_SCORE : -eng.MATE_SCORE)
              : 0;
            onPosDone(index, {
              side: eng.getSide(),
              status: st.state,
              winner: st.winner,
              scoreWhite: terminalScore,
              bestMoveUci: null,
              pvUci: [],
              depth: analysis.depth,
              bookMoves,
            });
            return;
          }
          const res = eng.search({
            depth: analysis.depth,
            timeLimitMs: 800,
            useBook: false,
          });
          onPosDone(index, {
            side: eng.getSide(),
            status: st.state,
            winner: st.winner,
            scoreWhite: res.scoreWhite,
            bestMoveUci: res.bestMoveUci,
            pvUci: res.pvUci || [],
            depth: res.depth,
            bookMoves,
          });
        }, 12);
      };

      let sendNext;
      try {
        analysis.worker = new Worker(ensureWorkerBlobUrl());
        analysis.worker.onmessage = (ev) => {
          const msg = ev.data;
          if (!msg || msg.reqId !== reqId) return;
          if (msg.type === "analyzeDone") {
            onPosDone(msg.index, msg.data);
          } else if (msg.type === "analyzeError") {
            runFallbackIndex(msg.index);
          }
        };
        analysis.worker.onerror = () => {
          terminateAnalysisWorker();
          runFallbackIndex(analysis.doneCount);
        };
        sendNext = (index) => {
          if (!analysis.worker) {
            runFallbackIndex(index);
            return;
          }
          analysis.worker.postMessage({
            type: "analyzePos",
            reqId,
            index,
            startFen: state.startFen,
            movesUci: state.movesUci.slice(0, index),
            depth: analysis.depth,
            timeLimitMs: timeLimitPerPos,
          });
        };
      } catch (err) {
        sendNext = runFallbackIndex;
      }

      sendNext(0);
    }

    function openAnalysisMode() {
      if (state.movesUci.length === 0) {
        showToast("Zatím nejsou odehrány žádné tahy k analýze.");
        return;
      }
      cancelSearch(false);
      dom.gameoverModal.classList.add("hidden");
      analysis.active = true;
      analysis.cursor = state.movesUci.length;

      dom.normalSidebar.classList.add("hidden");
      dom.analysisPanel.classList.remove("hidden");
      dom.btnHint.disabled = true;
      dom.btnUndo.disabled = true;

      const st = state.gameStatus;
      if (st.state === "checkmate") {
        dom.anResultSubtitle.textContent = `Výsledek: Šachmat — vyhrál ${st.winner === "w" ? "bílý" : "černý"}`;
      } else if (st.state === "ongoing") {
        dom.anResultSubtitle.textContent = `Rozehraná partie (${state.movesUci.length} půltahů)`;
      } else {
        dom.anResultSubtitle.textContent = `Výsledek: Remíza (${state.movesUci.length} půltahů)`;
      }

      goToAnalysisCursor(analysis.cursor);
      runGameAnalysis(false);
    }

    function exitAnalysisMode() {
      if (!analysis.active) return;
      analysis.active = false;
      analysis.running = false;
      analysis.reqId++;
      terminateAnalysisWorker();
      dom.btnAnRun.disabled = false;

      dom.analysisPanel.classList.add("hidden");
      dom.normalSidebar.classList.remove("hidden");
      dom.btnUndo.disabled = state.movesUci.length === 0;
      dom.btnHint.disabled = state.thinking || state.gameStatus.state !== "ongoing";

      updateEvalBar(state.whiteEval);
      buildBoard();
      updateStatusUI();
    }

    /* =========================================================================
       11. OVLÁDACÍ PRVKY, HLUBOKÉ NASTAVENÍ 0–20 A ŽIVOTNÍ CYKLUS
       ========================================================================= */
    function initDepthPills() {
      dom.depthPills.innerHTML = "";
      for (let d = 0; d <= 20; d++) {
        const btn = document.createElement("button");
        btn.type = "button";
        btn.dataset.depth = String(d);
        btn.textContent = String(d);
        btn.title = `Hloubka ${d} — ${DEPTH_META[d].label}`;
        const tier = DEPTH_META[d].tier;
        btn.className = "depth-pill" + (tier === "zero" ? " zero" : tier === "heavy" ? " heavy" : tier === "extreme" ? " extreme" : "");
        btn.addEventListener("click", () => setDepth(d));
        dom.depthPills.appendChild(btn);
      }
    }

    function setDepth(d) {
      const parsed = parseInt(d, 10);
      const val = Number.isNaN(parsed) ? 5 : Math.max(0, Math.min(20, parsed));
      state.depth = val;
      dom.depthSlider.value = String(val);
      dom.depthSlider.style.setProperty("--range-progress", `${(val / 20) * 100}%`);
      dom.depthSlider.setAttribute("aria-valuetext", `${val} - ${DEPTH_META[val].label}`);
      dom.depthValue.textContent = String(val);

      const meta = DEPTH_META[val];
      dom.depthTier.textContent = meta.label;
      dom.depthTier.className = "text-[11px] font-semibold " + (
        meta.tier === "extreme" ? "text-[#f07a72]" :
        meta.tier === "heavy" ? "text-[#f0a44d]" :
        meta.tier === "tricky" ? "text-[#d79cff]" :
        meta.tier === "rage" ? "text-[#ff9f43]" :
        meta.tier === "learner" ? "text-[#64d8d4]" :
        meta.tier === "draw" ? "text-[#d4ca87]" :
        meta.tier === "zero" ? "text-[#9cb8d6]" :
        "text-[#9ed265]"
      );
      dom.depthHint.textContent = meta.hint;

      dom.depthPills.querySelectorAll(".depth-pill").forEach((b) => {
        b.classList.toggle("active", parseInt(b.dataset.depth, 10) === val);
      });

      if (!state.thinking) {
        if (dom.statDepthLabel) dom.statDepthLabel.textContent = val === 0 ? "0 / 0 (náhodný)" : `0 / ${val}`;
      }
      updatePlayerHeaders();
      updateStatusUI();
    }

    function loadPosition(fen) {
      exitAnalysisMode();
      const test = createChessEngine();
      if (!test.loadFen(fen)) {
        showToast("Neplatný FEN řetězec!");
        return;
      }
      cancelSearch(false);
      state.startFen = test.getFen();
      state.movesUci = [];
      state.sanList = [];
      state.lastMoveUci = null;
      state.selectedSq = -1;
      state.legalForSelected = [];
      state.pendingPromo = null;
      state.modalDismissed = false;
      state.hintArrow = null;
      clearHintOptions();

      uiEngine.loadFen(state.startFen);
      if (worker) worker.postMessage({ type: "clearTT" });

      state.gameStatus = uiEngine.getGameStatus();
      const ev = uiEngine.evaluate();
      state.whiteEval = uiEngine.getSide() === "w" ? ev : -ev;
      dom.gameoverModal.classList.add("hidden");
      dom.promoModal.classList.add("hidden");
      dom.btnUndo.disabled = true;

      resetTelemetry();
      updateEvalBar(state.whiteEval);
      buildBoard();
      renderMovesList();
      updateStatusUI();

      if (state.gameStatus.state !== "ongoing") {
        showGameOverModal();
      } else {
        maybeTriggerAi();
      }
    }

    function newGame(fen = uiEngine.START_FEN) {
      if (state.mode === "pvai") {
        const activeSideBtn = document.querySelector(".side-btn.active-side");
        if (activeSideBtn && activeSideBtn.dataset.side === "r") {
          state.playerColor = Math.random() < 0.5 ? "w" : "b";
        }
        state.flipped = state.playerColor === "b";
      }
      analysis.gameKey = "";
      loadPosition(fen);
    }

    function undoMoveAction() {
      if (analysis.active) return;
      if (state.movesUci.length === 0) return;
      cancelSearch(false);
      dom.gameoverModal.classList.add("hidden");
      state.modalDismissed = false;

      let steps = 1;
      if (state.mode === "pvai" && state.movesUci.length >= 2 && uiEngine.getSide() === state.playerColor) {
        steps = 2;
      }

      for (let i = 0; i < steps && state.movesUci.length > 0; i++) {
        uiEngine.undoMove();
        state.movesUci.pop();
        state.sanList.pop();
      }

      state.lastMoveUci = state.movesUci.length > 0 ? state.movesUci[state.movesUci.length - 1] : null;
      state.selectedSq = -1;
      state.legalForSelected = [];
      state.gameStatus = uiEngine.getGameStatus();

      const ev = uiEngine.evaluate();
      state.whiteEval = uiEngine.getSide() === "w" ? ev : -ev;
      updateEvalBar(state.whiteEval);
      resetTelemetry();
      if (dom.statEval) dom.statEval.textContent = formatEval(state.whiteEval);
      clearHintOptions();
      dom.btnUndo.disabled = state.movesUci.length === 0;

      buildBoard();
      renderMovesList();
      updateStatusUI();
    }

    function stopAndPlayNow() {
      if (!state.thinking) return;
      const best = state.lastProgress && state.lastProgress.bestMoveUci;
      const purpose = state.thinkingPurpose;
      const progress = state.lastProgress;
      cancelSearch(true);

      if (purpose === "hint") {
        const legalCount = uiEngine.generateLegalMovesList().length;
        const candidates = progress && Array.isArray(progress.topMoves) ? progress.topMoves : [];
        if (candidates.length >= Math.min(3, legalCount)) {
          showHintChoices({ ...progress, topMoves: candidates, depth: progress.depth || 0 });
        } else {
          clearHintOptions("Výpočet zastaven. Klikni znovu na Nejlepší tahy.");
        }
        return;
      }

      if (!best) {
        showToast("Výpočet zastaven.");
        return;
      }

      const legal = uiEngine.generateLegalMovesList();
      const chosen = legal.find((m) => uiEngine.moveToUci(m) === best);
      if (chosen) {
        showToast(`Zahrán nejlepší dosavadní tah (hl. ${state.lastProgress.depth})`);
        executeMoveObject(chosen);
        if (state.mode === "aivai" && state.gameStatus.state === "ongoing") {
          state.aiVsAiTimer = setTimeout(() => maybeTriggerAi(), 300);
        }
      }
    }

    function setMode(mode) {
      exitAnalysisMode();
      state.mode = mode;
      document.querySelectorAll(".mode-btn").forEach((b) => {
        const active = b.dataset.mode === mode;
        b.className = "mode-btn rounded-lg py-1.5 text-xs font-bold transition " +
          (active ? "bg-[#312d27] text-white" : "text-[#9e978a] hover:text-white");
      });
      dom.sideRow.classList.toggle("hidden", mode !== "pvai");
      cancelSearch(false);
      updatePlayerHeaders();
      updateStatusUI();
      maybeTriggerAi();
    }

    function setSideChoice(choice) {
      document.querySelectorAll(".side-btn").forEach((b) => {
        const active = b.dataset.side === choice;
        b.classList.toggle("active-side", active);
        if (active) {
          b.className = "side-btn active-side px-3 py-1.5 rounded-lg text-xs font-bold bg-[#ece6da] text-[#171512] border border-white";
        } else {
          b.className = "side-btn px-3 py-1.5 rounded-lg text-xs font-bold bg-[#221f1b] text-[#d5cec2] border border-[#3c362e]";
        }
      });

      if (choice === "w" || choice === "b") {
        state.playerColor = choice;
        state.flipped = choice === "b";
      } else {
        state.playerColor = Math.random() < 0.5 ? "w" : "b";
        state.flipped = state.playerColor === "b";
      }
      cancelSearch(false);
      buildBoard();
      updateStatusUI();
      maybeTriggerAi();
    }

    // Propojení tlačítek a událostí
    dom.depthSlider.addEventListener("input", (e) => setDepth(e.target.value));
    dom.timeLimit.addEventListener("change", (e) => {
      state.timeLimitMs = parseInt(e.target.value, 10) || 0;
    });
    dom.toggleBook.addEventListener("change", (e) => {
      state.useBook = e.target.checked;
    });
    dom.togglePvArrow.addEventListener("change", (e) => {
      state.showPvArrow = e.target.checked;
      if (!e.target.checked && !analysis.active) {
        state.hintArrow = null;
        state.hintArrows = [];
        drawArrows();
      }
    });

    dom.btnNew.addEventListener("click", () => newGame());
    dom.btnUndo.addEventListener("click", undoMoveAction);
    dom.btnHint.addEventListener("click", () => {
      if (!analysis.active && state.gameStatus.state === "ongoing" && !state.thinking) {
        startSearch("hint");
      }
    });
    dom.btnStop.addEventListener("click", stopAndPlayNow);
    dom.btnFlip.addEventListener("click", () => {
      state.flipped = !state.flipped;
      buildBoard();
    });
    dom.btnSound.addEventListener("click", () => {
      soundEnabled = !soundEnabled;
      dom.soundIcon.textContent = soundEnabled ? "🔊" : "🔇";
      showToast(soundEnabled ? "Zvuky zapnuty." : "Zvuky vypnuty.");
    });

    dom.promoCancel.addEventListener("click", () => {
      dom.promoModal.classList.add("hidden");
      state.pendingPromo = null;
    });

    dom.btnStatusAnalyze.addEventListener("click", openAnalysisMode);
    dom.btnGoAnalyze.addEventListener("click", openAnalysisMode);
    dom.btnGoNew.addEventListener("click", () => newGame());
    dom.btnGoClose.addEventListener("click", () => {
      state.modalDismissed = true;
      dom.gameoverModal.classList.add("hidden");
    });

    // Ovládání panelu analýzy
    dom.btnAnClose.addEventListener("click", exitAnalysisMode);
    dom.btnAnRun.addEventListener("click", () => runGameAnalysis(true));
    dom.anNavFirst.addEventListener("click", () => goToAnalysisCursor(0));
    dom.anNavPrev.addEventListener("click", () => goToAnalysisCursor(analysis.cursor - 1));
    dom.anNavNext.addEventListener("click", () => goToAnalysisCursor(analysis.cursor + 1));
    dom.anNavLast.addEventListener("click", () => goToAnalysisCursor(state.movesUci.length));
    dom.anToggleArrow.addEventListener("change", (e) => {
      analysis.showBestArrow = e.target.checked;
      drawArrows();
    });
    dom.anJumpWorst.addEventListener("click", () => {
      if (analysis.summary && analysis.summary.worstMove) {
        goToAnalysisCursor(analysis.summary.worstMove.index + 1);
      }
    });

    document.querySelectorAll(".analysis-depth-btn").forEach((btn) => {
      btn.addEventListener("click", () => {
        const d = parseInt(btn.dataset.adepth, 10) || 10;
        analysis.depth = d;
        document.querySelectorAll(".analysis-depth-btn").forEach((b) => {
          b.classList.toggle("active", parseInt(b.dataset.adepth, 10) === d);
        });
        if (analysis.active) runGameAnalysis(false);
      });
    });

    document.querySelectorAll(".analysis-filter-btn").forEach((btn) => {
      btn.addEventListener("click", () => {
        analysis.filterErrors = btn.dataset.afilter === "errors";
        document.querySelectorAll(".analysis-filter-btn").forEach((b) => {
          b.classList.toggle("active", (b.dataset.afilter === "errors") === analysis.filterErrors);
        });
        renderAnalysisMovesList();
      });
    });

    // Kliknutí / tažení v grafu vývoje partie
    let graphScrubbing = false;
    function scrubGraphAt(ev) {
      if (state.movesUci.length === 0) return;
      const rect = dom.anGraphWrap.getBoundingClientRect();
      const ratio = Math.max(0, Math.min(1, (ev.clientX - rect.left) / rect.width));
      const idx = Math.round(ratio * state.movesUci.length);
      goToAnalysisCursor(idx);
    }
    dom.anGraphWrap.addEventListener("pointerdown", (ev) => {
      graphScrubbing = true;
      try { dom.anGraphWrap.setPointerCapture(ev.pointerId); } catch (err) {}
      scrubGraphAt(ev);
    });
    dom.anGraphWrap.addEventListener("pointermove", (ev) => {
      if (graphScrubbing) scrubGraphAt(ev);
    });
    dom.anGraphWrap.addEventListener("pointerup", (ev) => {
      graphScrubbing = false;
      try { dom.anGraphWrap.releasePointerCapture(ev.pointerId); } catch (err) {}
    });

    dom.btnCopyPgn.addEventListener("click", () => copyText(buildPgn(), "PGN zkopírováno do schránky!"));
    dom.btnCopyFen.addEventListener("click", () => copyText(uiEngine.getFen(), "FEN zkopírováno do schránky!"));
    dom.btnLoadFen.addEventListener("click", () => {
      const fen = dom.fenInput.value.trim();
      if (!fen) { showToast("Zadej nejprve FEN."); return; }
      newGame(fen);
      showToast("Pozice načtena.");
    });

    document.querySelectorAll(".preset-btn").forEach((b) => {
      b.addEventListener("click", () => {
        const fen = b.dataset.fen;
        dom.fenInput.value = fen;
        newGame(fen);
        showToast("Testovací pozice načtena.");
      });
    });

    document.querySelectorAll(".mode-btn").forEach((b) => {
      b.addEventListener("click", () => setMode(b.dataset.mode));
    });

    document.querySelectorAll(".side-btn").forEach((b) => {
      b.addEventListener("click", () => setSideChoice(b.dataset.side));
    });

    document.querySelectorAll(".theme-btn").forEach((b) => {
      b.addEventListener("click", () => {
        setBoardTheme(b.dataset.theme);
      });
    });

    const boardThemes = ["wood", "green", "slate", "ocean", "violet", "ember", "magic"];
    function setBoardTheme(theme, save = true) {
      const selected = boardThemes.includes(theme) ? theme : "wood";
      document.body.classList.remove(...boardThemes.filter((name) => name !== "wood").map((name) => `theme-${name}`));
      if (selected !== "wood") document.body.classList.add(`theme-${selected}`);
      document.querySelectorAll(".theme-btn").forEach((button) => {
        const active = button.dataset.theme === selected;
        button.classList.toggle("active", active);
        button.setAttribute("aria-pressed", String(active));
      });
      if (save) {
        try {
          localStorage.setItem("chess_board_theme_v1", selected);
        } catch (err) {
          // Theme selection remains usable when persistent storage is unavailable.
        }
      }
    }

    let savedBoardTheme = "wood";
    try {
      savedBoardTheme = localStorage.getItem("chess_board_theme_v1") || "wood";
    } catch (err) {
      savedBoardTheme = "wood";
    }
    setBoardTheme(savedBoardTheme, false);

    // Klávesové zkratky (ignorují se, pokud je otevřen modal pro import z fotky)
    document.addEventListener("keydown", (ev) => {
      const piModal = document.getElementById("photo-import-modal");
      if (piModal && !piModal.classList.contains("hidden")) return;
      if (ev.key === "Escape" && state.thinkingPurpose === "hint") {
        cancelSearch(false);
        clearHintOptions("Výpočet nejlepších tahů byl zastaven.");
        return;
      }
      if (ev.target.tagName === "INPUT" || ev.target.tagName === "TEXTAREA" || ev.target.tagName === "SELECT") return;
      if (analysis.active) {
        if (ev.key === "ArrowLeft") { ev.preventDefault(); goToAnalysisCursor(analysis.cursor - 1); }
        else if (ev.key === "ArrowRight") { ev.preventDefault(); goToAnalysisCursor(analysis.cursor + 1); }
        else if (ev.key === "Home") { ev.preventDefault(); goToAnalysisCursor(0); }
        else if (ev.key === "End") { ev.preventDefault(); goToAnalysisCursor(state.movesUci.length); }
        else if (ev.key === "Escape") { exitAnalysisMode(); }
        else if (ev.key === "f" || ev.key === "F") { state.flipped = !state.flipped; buildBoard(); }
        return;
      }
      if (ev.key === "f" || ev.key === "F") {
        state.flipped = !state.flipped;
        buildBoard();
      } else if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === "z") {
        ev.preventDefault();
        undoMoveAction();
      }
    });

    // Inicializace aplikace
    initDepthPills();
    setDepth(5);
    setSideChoice("w");
    spawnWorker();
    dom.btnUndo.disabled = true;
    updateEvalBar(0);
    buildBoard();
    renderMovesList();
    updateStatusUI();

    const dashboardBreakpoint = window.matchMedia("(max-width: 1279px)");
    const setWorkspaceTab = (tab) => {
      const isCompact = dashboardBreakpoint.matches;
      const isEngine = tab === "engine";
      const boardPanel = document.getElementById("board-panel");
      const analysisPanel = document.getElementById("analysis-panel");
      const statusCard = document.getElementById("normal-sidebar").firstElementChild;

      document.body.dataset.workspaceView = tab;
      boardPanel.classList.toggle("workspace-section-hidden", isCompact && !isEngine);
      analysisPanel.classList.toggle("workspace-section-hidden", isCompact && !isEngine);
      statusCard.classList.toggle("workspace-status-hidden", isCompact && tab !== "engine" && tab !== "game");

      document.querySelectorAll(".dashboard-section").forEach((section) => {
        const isActiveSection = section.dataset.workspaceSection === tab;
        section.classList.toggle("workspace-section-hidden", isCompact && !isActiveSection);
        section.open = !isCompact || isActiveSection;
      });

      document.querySelectorAll("[data-workspace-tab]").forEach((button) => {
        const isActiveTab = button.dataset.workspaceTab === tab;
        button.classList.toggle("btn-primary", isActiveTab);
        button.setAttribute("aria-pressed", String(isActiveTab));
      });
    };
    document.querySelectorAll("[data-workspace-tab]").forEach((button) => {
      button.addEventListener("click", () => setWorkspaceTab(button.dataset.workspaceTab));
    });
    setWorkspaceTab(document.body.dataset.workspaceView || "engine");
    if (dashboardBreakpoint.addEventListener) {
      dashboardBreakpoint.addEventListener("change", () => setWorkspaceTab(document.body.dataset.workspaceView));
    } else {
      dashboardBreakpoint.addListener(() => setWorkspaceTab(document.body.dataset.workspaceView));
    }

/* =========================================================================
       12. POČÍTAČ ELO (lokální ukládání, automatický i ruční zápis výsledků)
       ========================================================================= */
    (function () {
      const ELO_STORAGE_KEY = "chess_engine_0_24_elo_v1";
      const LEGACY_ELO_STORAGE_KEY = "chess_engine_0_23_elo_v1";
      const DEFAULT_PLAYER_ELO = 1200;
      const DEFAULT_BOT_ELOS = {
        0: 250, 1: 500, 2: 750, 3: 950, 4: 1150, 5: 1350, 6: 1520,
        7: 1680, 8: 1820, 9: 1950, 10: 2070, 11: 2180, 12: 2280, 13: 2370,
        14: 2450, 15: 2520, 16: 2590, 17: 2650, 18: 2710, 19: 2760, 20: 2820,
      };

      const el = {
        playerVal: document.getElementById("elo-player-val"),
        playerRecord: document.getElementById("elo-player-record"),
        botLabel: document.getElementById("elo-bot-label"),
        botVal: document.getElementById("elo-bot-val"),
        botRecord: document.getElementById("elo-bot-record"),
        lastDelta: document.getElementById("elo-last-delta"),
        storagePill: document.getElementById("elo-storage-pill"),
        chance: document.getElementById("elo-chance"),
        preview: document.getElementById("elo-preview"),
        modeNote: document.getElementById("elo-mode-note"),
        kSelect: document.getElementById("elo-k-select"),
        playerInput: document.getElementById("elo-player-input"),
        playerSave: document.getElementById("elo-player-save"),
        botInput: document.getElementById("elo-bot-input"),
        botSave: document.getElementById("elo-bot-save"),
        manualWin: document.getElementById("elo-manual-win"),
        manualDraw: document.getElementById("elo-manual-draw"),
        manualLoss: document.getElementById("elo-manual-loss"),
        historyNote: document.getElementById("elo-history-note"),
        resetBtn: document.getElementById("elo-reset-btn"),
      };

      if (!el.playerVal) return;

      function createDefaultStore() {
        const bots = {};
        for (let d = 0; d <= 20; d++) {
          bots[d] = { rating: DEFAULT_BOT_ELOS[d], w: 0, d: 0, l: 0 };
        }
        return {
          player: { rating: DEFAULT_PLAYER_ELO, w: 0, d: 0, l: 0 },
          kFactor: 32,
          bots,
          lastDelta: null,
        };
      }

      let storageAvailable = true;
      function loadStore() {
        const base = createDefaultStore();
        try {
          const raw = window.localStorage.getItem(ELO_STORAGE_KEY) || window.localStorage.getItem(LEGACY_ELO_STORAGE_KEY);
          if (!raw) return base;
          const parsed = JSON.parse(raw);
          if (parsed && parsed.player && Number.isFinite(parsed.player.rating)) {
            base.player.rating = clampRating(parsed.player.rating);
            base.player.w = Math.max(0, parseInt(parsed.player.w, 10) || 0);
            base.player.d = Math.max(0, parseInt(parsed.player.d, 10) || 0);
            base.player.l = Math.max(0, parseInt(parsed.player.l, 10) || 0);
          }
          if (parsed && [16, 24, 32, 40].includes(parseInt(parsed.kFactor, 10))) {
            base.kFactor = parseInt(parsed.kFactor, 10);
          }
          if (parsed && parsed.bots && typeof parsed.bots === "object") {
            for (let d = 0; d <= 20; d++) {
              const b = parsed.bots[d];
              if (b && Number.isFinite(b.rating)) {
                base.bots[d] = {
                  rating: clampRating(b.rating),
                  w: Math.max(0, parseInt(b.w, 10) || 0),
                  d: Math.max(0, parseInt(b.d, 10) || 0),
                  l: Math.max(0, parseInt(b.l, 10) || 0),
                };
              }
            }
          }
          if (parsed && parsed.lastDelta && Number.isFinite(parsed.lastDelta.player)) {
            base.lastDelta = parsed.lastDelta;
          }
        } catch (err) {
          storageAvailable = false;
        }
        return base;
      }

      function saveStore() {
        try {
          window.localStorage.setItem(ELO_STORAGE_KEY, JSON.stringify(eloStore));
          storageAvailable = true;
        } catch (err) {
          storageAvailable = false;
        }
        el.storagePill.textContent = storageAvailable ? "ULOŽENO" : "JEN V RELACI";
      }

      function clampRating(val) {
        return Math.max(100, Math.min(4000, Math.round(val)));
      }

      function expectedScore(ratingA, ratingB) {
        return 1 / (1 + Math.pow(10, (ratingB - ratingA) / 400));
      }

      function formatSigned(n) {
        return (n > 0 ? "+" : "") + n;
      }

      let eloStore = loadStore();
      let gameRated = false;
      let gameRecordedMoveCount = -1;

      function getCurrentBot() {
        const d = Math.max(0, Math.min(20, parseInt(state.depth, 10) || 0));
        if (!eloStore.bots[d]) {
          eloStore.bots[d] = { rating: DEFAULT_BOT_ELOS[d] || 1200, w: 0, d: 0, l: 0 };
        }
        return { depth: d, data: eloStore.bots[d] };
      }

      function applyMatchResult(scorePlayer, sourceLabel) {
        const { depth, data: bot } = getCurrentBot();
        const k = eloStore.kFactor;
        const expP = expectedScore(eloStore.player.rating, bot.rating);
        const expB = 1 - expP;

        const oldP = eloStore.player.rating;
        const oldB = bot.rating;
        const newP = clampRating(oldP + k * (scorePlayer - expP));
        const newB = clampRating(oldB + k * ((1 - scorePlayer) - expB));
        const deltaP = newP - oldP;
        const deltaB = newB - oldB;

        eloStore.player.rating = newP;
        bot.rating = newB;

        if (scorePlayer === 1) {
          eloStore.player.w++;
          bot.l++;
        } else if (scorePlayer === 0.5) {
          eloStore.player.d++;
          bot.d++;
        } else {
          eloStore.player.l++;
          bot.w++;
        }

        const resText = scorePlayer === 1 ? "Výhra" : scorePlayer === 0.5 ? "Remíza" : "Prohra";
        eloStore.lastDelta = {
          player: deltaP,
          bot: deltaB,
          depth,
          result: resText,
          source: sourceLabel,
        };

        saveStore();
        renderEloUI();
        showToast(`Elo aktualizováno (${resText}): Ty ${formatSigned(deltaP)} (${newP}) • Bot ${DEPTH_META[depth].label} ${formatSigned(deltaB)} (${newB})`);
      }

      function renderEloUI() {
        const { depth, data: bot } = getCurrentBot();
        const expP = expectedScore(eloStore.player.rating, bot.rating);
        const k = eloStore.kFactor;
        const dWin = clampRating(eloStore.player.rating + k * (1 - expP)) - eloStore.player.rating;
        const dDraw = clampRating(eloStore.player.rating + k * (0.5 - expP)) - eloStore.player.rating;
        const dLoss = clampRating(eloStore.player.rating + k * (0 - expP)) - eloStore.player.rating;

        el.playerVal.textContent = String(eloStore.player.rating);
        el.playerRecord.textContent = `${eloStore.player.w}V • ${eloStore.player.d}R • ${eloStore.player.l}P`;

        el.botLabel.textContent = `Bot (${DEPTH_META[depth].label})`;
        el.botVal.textContent = String(bot.rating);
        el.botRecord.textContent = `${bot.w}V • ${bot.d}R • ${bot.l}P`;

        el.chance.textContent = `Šance: ${Math.round(expP * 100)} %`;
        el.preview.textContent = `${formatSigned(dWin)} / ${formatSigned(dDraw)} / ${formatSigned(dLoss)}`;
        el.kSelect.value = String(k);
        el.storagePill.textContent = storageAvailable ? "ULOŽENO" : "JEN V RELACI";

        if (document.activeElement !== el.playerInput) {
          el.playerInput.value = String(eloStore.player.rating);
        }
        if (document.activeElement !== el.botInput) {
          el.botInput.value = String(bot.rating);
        }

        if (eloStore.lastDelta) {
          const ld = eloStore.lastDelta;
          el.lastDelta.classList.remove("hidden", "elo-delta-pos", "elo-delta-neg", "elo-delta-zero");
          el.lastDelta.classList.add(
            ld.player > 0 ? "elo-delta-pos" : ld.player < 0 ? "elo-delta-neg" : "elo-delta-zero"
          );
          el.lastDelta.textContent = `${formatSigned(ld.player)} Elo`;
          el.historyNote.textContent = `Naposledy: ${ld.result} vs hl. ${ld.depth} (${formatSigned(ld.player)} / ${formatSigned(ld.bot)})`;
        } else {
          el.lastDelta.classList.add("hidden");
          el.historyNote.textContent = "Uloženo lokálně v prohlížeči";
        }

        el.modeNote.classList.toggle("hidden", state.mode === "pvai");
      }

      const origSetDepth = setDepth;
      setDepth = function (d) {
        origSetDepth(d);
        renderEloUI();
      };

      const origUpdateStatusUI = updateStatusUI;
      updateStatusUI = function () {
        origUpdateStatusUI();
        el.modeNote.classList.toggle("hidden", state.mode === "pvai");
      };

      const origNewGame = newGame;
      newGame = function (fen) {
        gameRated = false;
        gameRecordedMoveCount = -1;
        origNewGame(fen);
        renderEloUI();
      };

      const origExecuteMoveObject = executeMoveObject;
      executeMoveObject = function (moveInt) {
        origExecuteMoveObject(moveInt);
        if (
          state.gameStatus.state !== "ongoing" &&
          state.mode === "pvai" &&
          (!gameRated || gameRecordedMoveCount !== state.movesUci.length)
        ) {
          gameRated = true;
          gameRecordedMoveCount = state.movesUci.length;
          let scorePlayer = 0.5;
          if (state.gameStatus.state === "checkmate") {
            scorePlayer = state.gameStatus.winner === state.playerColor ? 1 : 0;
          }
          applyMatchResult(scorePlayer, "auto");
        }
      };

      el.kSelect.addEventListener("change", () => {
        const val = parseInt(el.kSelect.value, 10);
        if ([16, 24, 32, 40].includes(val)) {
          eloStore.kFactor = val;
          saveStore();
          renderEloUI();
        }
      });

      el.playerSave.addEventListener("click", () => {
        const v = parseInt(el.playerInput.value, 10);
        if (!Number.isFinite(v) || v < 100 || v > 4000) {
          showToast("Zadej Elo hráče v rozmezí 100–4000.");
          return;
        }
        eloStore.player.rating = clampRating(v);
        saveStore();
        renderEloUI();
        showToast(`Elo hráče nastaveno na ${eloStore.player.rating}.`);
      });

      el.botSave.addEventListener("click", () => {
        const v = parseInt(el.botInput.value, 10);
        if (!Number.isFinite(v) || v < 100 || v > 4000) {
          showToast("Zadej Elo bota v rozmezí 100–4000.");
          return;
        }
        const { depth, data: bot } = getCurrentBot();
        bot.rating = clampRating(v);
        saveStore();
        renderEloUI();
        showToast(`Elo bota (${DEPTH_META[depth].label}) nastaveno na ${bot.rating}.`);
      });

      el.manualWin.addEventListener("click", () => applyMatchResult(1, "manual"));
      el.manualDraw.addEventListener("click", () => applyMatchResult(0.5, "manual"));
      el.manualLoss.addEventListener("click", () => applyMatchResult(0, "manual"));

      el.resetBtn.addEventListener("click", () => {
        eloStore = createDefaultStore();
        gameRated = false;
        gameRecordedMoveCount = -1;
        saveStore();
        renderEloUI();
        showToast("Všechna Elo byla resetována na výchozí hodnoty.");
      });

      renderEloUI();
    })();

/* =========================================================================
       13. IMPORT ROZEHRANÉ HRY Z FOTKY / SCREENSHOTU (perspektiva + CV + editor)
       -------------------------------------------------------------------------
       Podporuje:
       - Vyfocení zadní kamerou na mobilu, živou webkameru s vodící mřížkou,
         nahrání souboru, drag & drop i vložení screenshotu ze schránky (Ctrl+V).
       - Automatickou detekci okrajů šachovnice + ruční doladění 4 rohů s lupou.
       - Přesnou projektivní transformaci (homografii) do pohledu 512×512 seshora.
       - Lokální offline rozpoznání (adaptivní pozadí, scanline maska, barva
         vnitřku figur, porovnání se SVG i vektorovými šablonami, šachová pravidla).
       - Interaktivní editor s posuvníkem průhledného překrytí přes fotku.
       ========================================================================= */
    (function () {
      const WARP_SIZE = 512;
      const SQ_PX = WARP_SIZE / 8; // 64 px

      const PIECE_LABELS = {
        wK: "Bílý král", wQ: "Bílá dáma", wR: "Bílá věž", wB: "Bílý střelec", wN: "Bílý jezdec", wP: "Bílý pěšec",
        bK: "Černý král", bQ: "Černá dáma", bR: "Černá věž", bB: "Černý střelec", bN: "Černý jezdec", bP: "Černý pěšec",
        "": "Vymazat pole",
      };
      const WHITE_KEYS = ["wK", "wQ", "wR", "wB", "wN", "wP"];
      const BLACK_KEYS = ["bK", "bQ", "bR", "bB", "bN", "bP"];
      const KEY_TO_FEN = {
        wK: "K", wQ: "Q", wR: "R", wB: "B", wN: "N", wP: "P",
        bK: "k", bQ: "q", bR: "r", bB: "b", bN: "n", bP: "p",
      };
      const FEN_TO_KEY = {
        K: "wK", Q: "wQ", R: "wR", B: "wB", N: "wN", P: "wP",
        k: "bK", q: "bQ", r: "bR", b: "bB", n: "bN", p: "bP",
      };

      const el = {
        modal: document.getElementById("photo-import-modal"),
        openBtn1: document.getElementById("btn-photo-import"),
        openBtn2: document.getElementById("btn-photo-import-2"),
        closeBtn: document.getElementById("pi-close"),
        pill1: document.getElementById("pi-pill-1"),
        pill2: document.getElementById("pi-pill-2"),
        pill3: document.getElementById("pi-pill-3"),
        step1: document.getElementById("pi-step-1"),
        step2: document.getElementById("pi-step-2"),
        step3: document.getElementById("pi-step-3"),
        inputCamera: document.getElementById("pi-input-camera"),
        inputFile: document.getElementById("pi-input-file"),
        dropzone: document.getElementById("pi-dropzone"),
        btnCameraFile: document.getElementById("pi-btn-camera-file"),
        btnWebcam: document.getElementById("pi-btn-webcam"),
        btnUpload: document.getElementById("pi-btn-upload"),
        btnPaste: document.getElementById("pi-btn-paste"),
        webcamBox: document.getElementById("pi-webcam-box"),
        video: document.getElementById("pi-video"),
        btnSnap: document.getElementById("pi-btn-snap"),
        btnWebcamSwitch: document.getElementById("pi-btn-webcam-switch"),
        btnWebcamStop: document.getElementById("pi-btn-webcam-stop"),
        alignHint: document.getElementById("pi-align-hint"),
        alignCanvas: document.getElementById("pi-align-canvas"),
        loupe: document.getElementById("pi-loupe"),
        btnAutodetect: document.getElementById("pi-btn-autodetect"),
        btnFullRect: document.getElementById("pi-btn-full-rect"),
        btnChangeImg: document.getElementById("pi-btn-change-img"),
        orientW: document.getElementById("pi-orient-w"),
        orientB: document.getElementById("pi-orient-b"),
        btnRot90Align: document.getElementById("pi-btn-rot90-align"),
        btnBack1: document.getElementById("pi-btn-back-1"),
        btnDetect: document.getElementById("pi-btn-detect"),
        detectSummary: document.getElementById("pi-detect-summary"),
        btnRerun: document.getElementById("pi-btn-rerun"),
        warpedPreview: document.getElementById("pi-warped-preview"),
        overlayCanvas: document.getElementById("pi-overlay-canvas"),
        editorFrame: document.getElementById("pi-editor-frame"),
        editorGrid: document.getElementById("pi-editor-grid"),
        btnHoldPhoto: document.getElementById("pi-btn-hold-photo"),
        overlaySlider: document.getElementById("pi-overlay-slider"),
        overlayVal: document.getElementById("pi-overlay-val"),
        paletteWhite: document.getElementById("pi-palette-white"),
        paletteBlack: document.getElementById("pi-palette-black"),
        brushLabel: document.getElementById("pi-brush-label"),
        brushErase: document.getElementById("pi-brush-erase"),
        btnFlipBoard: document.getElementById("pi-btn-flip-board"),
        btnRot90Edit: document.getElementById("pi-btn-rot90-edit"),
        btnClear: document.getElementById("pi-btn-clear"),
        btnResetStart: document.getElementById("pi-btn-reset-start"),
        turnW: document.getElementById("pi-turn-w"),
        turnB: document.getElementById("pi-turn-b"),
        crK: document.getElementById("pi-cr-K"),
        crQ: document.getElementById("pi-cr-Q"),
        crk: document.getElementById("pi-cr-k"),
        crq: document.getElementById("pi-cr-q"),
        postMode: document.getElementById("pi-post-mode"),
        validation: document.getElementById("pi-validation"),
        fenPreview: document.getElementById("pi-fen-preview"),
        btnBack2: document.getElementById("pi-btn-back-2"),
        btnImport: document.getElementById("pi-btn-import"),
        btnImportHint: document.getElementById("pi-btn-import-hint"),
      };

      const arEl = {
        panel: document.getElementById("ar-mode-panel"),
        stage: document.getElementById("ar-stage"),
        frame: document.getElementById("ar-camera-frame"),
        video: document.getElementById("ar-video"),
        overlay: document.getElementById("ar-overlay"),
        status: document.getElementById("ar-status"),
        import: document.getElementById("ar-import"),
        close: document.getElementById("ar-close"),
        engineMode: document.getElementById("mode-engine"),
        arMode: document.getElementById("mode-ar"),
      };

      if (!el.modal) return;

      try {
        localStorage.removeItem("chess_photo_import_gemini_key_v1");
        localStorage.removeItem("chess_photo_import_gemini_model_v1");
      } catch (err) {}

      const srcCanvas = document.createElement("canvas");
      const srcCtx = srcCanvas.getContext("2d", { willReadFrequently: true });
      const warpedCanvas = document.createElement("canvas");
      warpedCanvas.width = WARP_SIZE;
      warpedCanvas.height = WARP_SIZE;
      const warpedCtx = warpedCanvas.getContext("2d", { willReadFrequently: true });
      const arSourceCanvas = document.createElement("canvas");
      const arSourceCtx = arSourceCanvas.getContext("2d", { willReadFrequently: true });
      const arTrackCanvas = document.createElement("canvas");
      const arTrackCtx = arTrackCanvas.getContext("2d", { willReadFrequently: true });

      const piState = {
        step: 1,
        srcW: 0,
        srcH: 0,
        corners: [
          { x: 0, y: 0 },
          { x: 1, y: 0 },
          { x: 1, y: 1 },
          { x: 0, y: 1 },
        ],
        bottomColor: "w", // 'w' | 'b'
        srcMode: "auto",  // 'auto' | 'screen' | 'real'
        detectedMode: "screen",
        board: Array.from({ length: 8 }, () => Array(8).fill("")),
        uncertain: Array.from({ length: 8 }, () => Array(8).fill(false)),
        brush: "wP",
        turn: "w",
        castling: { K: true, Q: true, k: true, q: true },
        stream: null,
        facingMode: "environment",
        dragCorner: -1,
        dragPointerId: null,
        lastDetectValid: true,
        svgTemplatesReady: false,
      };

      const arState = {
        active: false,
        stream: null,
        frameHandle: 0,
        lastScanAt: 0,
        lastOverlayAt: 0,
        lastTrackedVideoTime: -1,
        scanning: false,
        manualCorners: false,
        dragCorner: -1,
        dragPointerId: null,
        trackingLost: false,
        trackedCorners: null,
        trackedAnchors: null,
        trackGray: null,
        bottomColor: "w",
        turn: "w",
        candidateFen: "",
        candidateCount: 0,
        stableFen: "",
        requestedFen: "",
        searchingFen: "",
        stablePieceCount: 0,
        bestMove: "",
        searchId: 0,
        worker: null,
        validationEngine: null,
        corners: null,
        completedFen: "",
        completedMove: "",
      };

      /* ---- Pomocné funkce pro UI modalu a kameru ---- */
      function stopWebcam() {
        if (piState.stream) {
          piState.stream.getTracks().forEach((t) => {
            try { t.stop(); } catch (err) {}
          });
          piState.stream = null;
        }
        el.video.srcObject = null;
        el.webcamBox.classList.add("hidden");
        el.webcamBox.classList.remove("flex");
      }

      async function startWebcam() {
        if (!navigator.mediaDevices || !navigator.mediaDevices.getUserMedia) {
          showToast("Živá kamera není v tomto prohlížeči dostupná. Použij nahrání nebo vyfocení mobilem.");
          return;
        }
        stopWebcam();
        try {
          const stream = await navigator.mediaDevices.getUserMedia({
            video: {
              facingMode: { ideal: piState.facingMode },
              width: { ideal: 1280 },
              height: { ideal: 1280 },
            },
            audio: false,
          });
          piState.stream = stream;
          el.video.srcObject = stream;
          el.webcamBox.classList.remove("hidden");
          el.webcamBox.classList.add("flex");
          try {
            const devs = await navigator.mediaDevices.enumerateDevices();
            const cams = devs.filter((d) => d.kind === "videoinput");
            el.btnWebcamSwitch.classList.toggle("hidden", cams.length < 2);
          } catch (err) {}
        } catch (err) {
          showToast("Přístup ke kameře byl zamítnut nebo není dostupná.");
        }
      }

      function setStep(step) {
        piState.step = step;
        if (step !== 1) stopWebcam();
        el.step1.classList.toggle("hidden", step !== 1);
        el.step1.classList.toggle("flex", step === 1);
        el.step2.classList.toggle("hidden", step !== 2);
        el.step2.classList.toggle("flex", step === 2);
        el.step3.classList.toggle("hidden", step !== 3);
        el.step3.classList.toggle("flex", step === 3);

        [el.pill1, el.pill2, el.pill3].forEach((p, idx) => {
          const s = idx + 1;
          p.classList.toggle("active", s === step);
          p.classList.toggle("done", s < step);
        });

        if (step === 2) drawAlignCanvas();
        if (step === 3) {
          syncWarpedPreviews();
          renderEditorBoard();
          syncCastlingFromBoard();
          updateValidationAndFen();
        }
      }

      function openModal() {
        if (!arEl.panel.classList.contains("hidden")) closeArMode();
        ensureTemplatesReady();
        preloadSvgTemplatesAsync();
        el.modal.classList.remove("hidden");
        if (piState.srcW > 0 && piState.step > 1) {
          setStep(piState.step);
        } else {
          setStep(1);
        }
      }

      function closeModal() {
        stopWebcam();
        el.loupe.classList.add("hidden");
        piState.dragCorner = -1;
        el.modal.classList.add("hidden");
      }

      function setSourceFromDrawable(drawable, width, height) {
        const maxDim = 1200;
        let tw = width;
        let th = height;
        if (tw > maxDim || th > maxDim) {
          const scale = maxDim / Math.max(tw, th);
          tw = Math.max(64, Math.round(tw * scale));
          th = Math.max(64, Math.round(th * scale));
        }
        srcCanvas.width = tw;
        srcCanvas.height = th;
        srcCtx.drawImage(drawable, 0, 0, tw, th);
        piState.srcW = tw;
        piState.srcH = th;

        el.alignCanvas.width = tw;
        el.alignCanvas.height = th;

        const detected = autoDetectBoardCorners(srcCanvas);
        piState.corners = detected.corners;
        el.alignHint.textContent = detected.autoFound
          ? "Šachovnice byla automaticky zaměřena — zkontroluj prosím rohy 1–4 a případně je jemně posuň."
          : "Přetáhni rohy 1–4 přesně na vnější okraje šachovnice (při tažení se zobrazí lupa).";

        setStep(2);
      }

      function handleImageFile(file) {
        if (!file || !file.type.startsWith("image/")) {
          showToast("Vyber prosím platný obrázek (JPG, PNG, WebP…).");
          return;
        }
        const url = URL.createObjectURL(file);
        const img = new Image();
        img.onload = () => {
          URL.revokeObjectURL(url);
          setSourceFromDrawable(img, img.naturalWidth || img.width, img.naturalHeight || img.height);
        };
        img.onerror = () => {
          URL.revokeObjectURL(url);
          showToast("Obrázek se nepodařilo načíst.");
        };
        img.src = url;
      }

      function rotateSource90CW() {
        if (piState.srcW === 0) return;
        const tmp = document.createElement("canvas");
        tmp.width = piState.srcH;
        tmp.height = piState.srcW;
        const tctx = tmp.getContext("2d");
        tctx.translate(tmp.width / 2, tmp.height / 2);
        tctx.rotate(Math.PI / 2);
        tctx.drawImage(srcCanvas, -piState.srcW / 2, -piState.srcH / 2);

        // Přepočet 4 rohů (otočení o 90° po směru hodinových ručiček)
        const oldH = piState.srcH;
        piState.corners = piState.corners.map((p) => ({
          x: Math.max(0, Math.min(tmp.width, oldH - p.y)),
          y: Math.max(0, Math.min(tmp.height, p.x)),
        }));
        // Posunout indexování rohů tak, aby 0 zůstal nahoře vlevo
        piState.corners = normalizeQuadOrder(piState.corners);

        srcCanvas.width = tmp.width;
        srcCanvas.height = tmp.height;
        srcCtx.drawImage(tmp, 0, 0);
        piState.srcW = tmp.width;
        piState.srcH = tmp.height;
        el.alignCanvas.width = tmp.width;
        el.alignCanvas.height = tmp.height;
        drawAlignCanvas();
      }

      function setDefaultInsetCorners() {
        const w = piState.srcW;
        const h = piState.srcH;
        const size = Math.min(w, h) * 0.84;
        const x0 = (w - size) / 2;
        const y0 = (h - size) / 2;
        piState.corners = [
          { x: x0, y: y0 },
          { x: x0 + size, y: y0 },
          { x: x0 + size, y: y0 + size },
          { x: x0, y: y0 + size },
        ];
      }

      function normalizeQuadOrder(pts) {
        const cx = pts.reduce((s, p) => s + p.x, 0) / 4;
        const cy = pts.reduce((s, p) => s + p.y, 0) / 4;
        const sorted = pts.slice().sort((a, b) => Math.atan2(a.y - cy, a.x - cx) - Math.atan2(b.y - cy, b.x - cx));
        // Najít roh s nejmenším x+y jako horní levý (index 0)
        let tlIdx = 0;
        let bestSum = Infinity;
        for (let i = 0; i < 4; i++) {
          const sum = sorted[i].x + sorted[i].y;
          if (sum < bestSum) { bestSum = sum; tlIdx = i; }
        }
        return [
          sorted[tlIdx],
          sorted[(tlIdx + 1) % 4],
          sorted[(tlIdx + 2) % 4],
          sorted[(tlIdx + 3) % 4],
        ];
      }

      /* ---- Homografie (Heckbertova uzavřená formule jednotkový čtverec -> čtyřúhelník) ---- */
      function computeHomography(corners) {
        const [p0, p1, p2, p3] = corners;
        const dx1 = p1.x - p2.x;
        const dx2 = p3.x - p2.x;
        const dx3 = p0.x - p1.x + p2.x - p3.x;
        const dy1 = p1.y - p2.y;
        const dy2 = p3.y - p2.y;
        const dy3 = p0.y - p1.y + p2.y - p3.y;

        if (Math.abs(dx3) < 1e-6 && Math.abs(dy3) < 1e-6) {
          return {
            a: p1.x - p0.x, b: p2.x - p1.x, c: p0.x,
            d: p1.y - p0.y, e: p2.y - p1.y, f: p0.y,
            g: 0, h: 0,
          };
        }
        const det = dx1 * dy2 - dx2 * dy1;
        if (Math.abs(det) < 1e-6) return null;
        const g = (dx3 * dy2 - dx2 * dy3) / det;
        const h = (dx1 * dy3 - dx3 * dy1) / det;
        return {
          a: p1.x - p0.x + g * p1.x,
          b: p3.x - p0.x + h * p3.x,
          c: p0.x,
          d: p1.y - p0.y + g * p1.y,
          e: p3.y - p0.y + h * p3.y,
          f: p0.y,
          g, h,
        };
      }

      function applyHomography(H, u, v) {
        const w = H.g * u + H.h * v + 1;
        return {
          x: (H.a * u + H.b * v + H.c) / w,
          y: (H.d * u + H.e * v + H.f) / w,
        };
      }

      function isConvexQuad(pts) {
        let sign = 0;
        for (let i = 0; i < 4; i++) {
          const a = pts[i];
          const b = pts[(i + 1) % 4];
          const c = pts[(i + 2) % 4];
          const cross = (b.x - a.x) * (c.y - b.y) - (b.y - a.y) * (c.x - b.x);
          if (Math.abs(cross) < 5) return false;
          const s = cross > 0 ? 1 : -1;
          if (sign === 0) sign = s;
          else if (sign !== s) return false;
        }
        return true;
      }

      function warpToCanvas(sourceCanvas, corners, outCanvas) {
        const H = computeHomography(corners);
        if (!H || !isConvexQuad(corners)) return false;

        const sw = sourceCanvas.width;
        const sh = sourceCanvas.height;
        const sData = sourceCanvas.getContext("2d", { willReadFrequently: true }).getImageData(0, 0, sw, sh).data;

        const dw = outCanvas.width;
        const dh = outCanvas.height;
        const octx = outCanvas.getContext("2d", { willReadFrequently: true });
        const outImg = octx.createImageData(dw, dh);
        const oData = outImg.data;

        const invW = 1 / dw;
        const invH = 1 / dh;

        for (let dy = 0; dy < dh; dy++) {
          const v = (dy + 0.5) * invH;
          const rowOff = dy * dw * 4;
          for (let dx = 0; dx < dw; dx++) {
            const u = (dx + 0.5) * invW;
            const den = H.g * u + H.h * v + 1;
            const sx = (H.a * u + H.b * v + H.c) / den;
            const sy = (H.d * u + H.e * v + H.f) / den;

            const oi = rowOff + dx * 4;
            if (sx < 0 || sy < 0 || sx >= sw - 1 || sy >= sh - 1) {
              const cx = Math.max(0, Math.min(sw - 1, Math.round(sx)));
              const cy = Math.max(0, Math.min(sh - 1, Math.round(sy)));
              const si = (cy * sw + cx) * 4;
              oData[oi] = sData[si];
              oData[oi + 1] = sData[si + 1];
              oData[oi + 2] = sData[si + 2];
              oData[oi + 3] = 255;
              continue;
            }

            // Bilineární interpolace pro ostrý narovnaný obraz
            const x0 = sx | 0;
            const y0 = sy | 0;
            const fx = sx - x0;
            const fy = sy - y0;
            const w00 = (1 - fx) * (1 - fy);
            const w10 = fx * (1 - fy);
            const w01 = (1 - fx) * fy;
            const w11 = fx * fy;

            const i00 = (y0 * sw + x0) * 4;
            const i10 = i00 + 4;
            const i01 = i00 + sw * 4;
            const i11 = i01 + 4;

            oData[oi] = sData[i00] * w00 + sData[i10] * w10 + sData[i01] * w01 + sData[i11] * w11;
            oData[oi + 1] = sData[i00 + 1] * w00 + sData[i10 + 1] * w10 + sData[i01 + 1] * w01 + sData[i11 + 1] * w11;
            oData[oi + 2] = sData[i00 + 2] * w00 + sData[i10 + 2] * w10 + sData[i01 + 2] * w01 + sData[i11 + 2] * w11;
            oData[oi + 3] = 255;
          }
        }
        octx.putImageData(outImg, 0, 0);
        return true;
      }

      /* ---- Automatická detekce 4 rohů šachovnice (screenshoty + rovné fotky) ---- */
      function computeCheckerParityScore(gray, gw, gh, x0, y0, size) {
        if (size < 64) return 0;
        const step = size / 8;
        const evens = [];
        const odds = [];
        for (let r = 0; r < 8; r++) {
          for (let c = 0; c < 8; c++) {
            // Vzorkujeme 4 rohy každé buňky, abychom se vyhnuli figurkám uprostřed
            const samples = [];
            const bx = x0 + c * step;
            const by = y0 + r * step;
            const offs = [
              [0.14, 0.14], [0.86, 0.14], [0.14, 0.86], [0.86, 0.86],
              [0.14, 0.50], [0.86, 0.50],
            ];
            for (let k = 0; k < offs.length; k++) {
              const px = Math.round(bx + offs[k][0] * step);
              const py = Math.round(by + offs[k][1] * step);
              if (px >= 0 && py >= 0 && px < gw && py < gh) {
                samples.push(gray[py * gw + px]);
              }
            }
            if (samples.length < 3) continue;
            samples.sort((a, b) => a - b);
            const med = samples[samples.length >> 1];
            if (((r + c) & 1) === 0) evens.push(med);
            else odds.push(med);
          }
        }
        if (evens.length < 18 || odds.length < 18) return 0;
        const mean = (a) => a.reduce((s, v) => s + v, 0) / a.length;
        const me = mean(evens);
        const mo = mean(odds);
        const diff = Math.abs(me - mo);
        if (diff < 16) return 0;
        const ve = Math.sqrt(evens.reduce((s, v) => s + (v - me) * (v - me), 0) / evens.length);
        const vo = Math.sqrt(odds.reduce((s, v) => s + (v - mo) * (v - mo), 0) / odds.length);
        // Penalizace příliš nejednotných polí (např. pruhovaný webový text)
        return diff / (8 + ve + vo);
      }

      function computePerspectiveCheckerScore(gray, width, height, corners) {
        if (!isConvexQuad(corners)) return 0;
        const H = computeHomography(corners);
        if (!H) return 0;
        const even = [];
        const odd = [];
        const offsets = [[0.22, 0.22], [0.78, 0.22], [0.22, 0.78], [0.78, 0.78]];

        for (let row = 0; row < 8; row++) {
          for (let col = 0; col < 8; col++) {
            let sum = 0;
            let count = 0;
            for (const [ox, oy] of offsets) {
              const p = applyHomography(H, (col + ox) / 8, (row + oy) / 8);
              const x = Math.round(p.x);
              const y = Math.round(p.y);
              if (x >= 0 && y >= 0 && x < width && y < height) {
                sum += gray[y * width + x];
                count++;
              }
            }
            if (count < 3) continue;
            const target = ((row + col) & 1) === 0 ? even : odd;
            target.push(sum / count);
          }
        }
        if (even.length < 18 || odd.length < 18) return 0;
        const mean = (values) => values.reduce((sum, value) => sum + value, 0) / values.length;
        const evenMean = mean(even);
        const oddMean = mean(odd);
        const difference = Math.abs(evenMean - oddMean);
        if (difference < 14) return 0;
        const evenSpread = Math.sqrt(even.reduce((sum, value) => sum + (value - evenMean) ** 2, 0) / even.length);
        const oddSpread = Math.sqrt(odd.reduce((sum, value) => sum + (value - oddMean) ** 2, 0) / odd.length);
        return difference / (8 + evenSpread + oddSpread);
      }

      function detectPerspectiveBoardCorners(gray, width, height, scale) {
        const diagonal = Math.ceil(Math.hypot(width, height));
        const rhoCount = diagonal * 2 + 1;
        const accumulator = new Uint16Array(180 * rhoCount);
        const angleStrength = new Float32Array(180);
        const edgeThreshold = 65;
        let edgeCount = 0;

        for (let y = 1; y < height - 1; y++) {
          for (let x = 1; x < width - 1; x++) {
            const i = y * width + x;
            const gx = -gray[i - width - 1] + gray[i - width + 1] -
              2 * gray[i - 1] + 2 * gray[i + 1] -
              gray[i + width - 1] + gray[i + width + 1];
            const gy = -gray[i - width - 1] - 2 * gray[i - width] - gray[i - width + 1] +
              gray[i + width - 1] + 2 * gray[i + width] + gray[i + width + 1];
            if (Math.hypot(gx, gy) < edgeThreshold) continue;
            edgeCount++;
            let angle = Math.round(Math.atan2(gy, gx) * 180 / Math.PI);
            if (angle < 0) angle += 180;
            if (angle >= 180) angle -= 180;
            for (let offset = -2; offset <= 2; offset++) {
              const theta = (angle + offset + 180) % 180;
              const radians = theta * Math.PI / 180;
              const rho = Math.round(x * Math.cos(radians) + y * Math.sin(radians)) + diagonal;
              accumulator[theta * rhoCount + rho]++;
              angleStrength[theta]++;
            }
          }
        }
        if (edgeCount < 100) return null;

        let dominantAngle = 0;
        let dominantStrength = 0;
        for (let angle = 0; angle < 180; angle++) {
          let strength = 0;
          for (let offset = -12; offset <= 12; offset++) {
            strength += angleStrength[(angle + offset + 180) % 180];
          }
          if (strength > dominantStrength) {
            dominantStrength = strength;
            dominantAngle = angle;
          }
        }

        const peaks = [];
        const minVotes = Math.max(18, Math.round(Math.min(width, height) * 0.09));
        for (let angle = 0; angle < 180; angle++) {
          for (let rhoIndex = 4; rhoIndex < rhoCount - 4; rhoIndex++) {
            const votes = accumulator[angle * rhoCount + rhoIndex];
            if (votes < minVotes) continue;
            let isPeak = true;
            for (let da = -2; da <= 2 && isPeak; da++) {
              const neighborAngle = (angle + da + 180) % 180;
              for (let dr = -3; dr <= 3; dr++) {
                if (da === 0 && dr === 0) continue;
                if (accumulator[neighborAngle * rhoCount + rhoIndex + dr] > votes) {
                  isPeak = false;
                  break;
                }
              }
            }
            if (isPeak) peaks.push({ angle, rho: rhoIndex - diagonal, votes });
          }
        }
        peaks.sort((a, b) => b.votes - a.votes);

        const lines = [];
        for (const line of peaks) {
          const duplicate = lines.some((other) => {
            const delta = Math.abs(line.angle - other.angle);
            const angleDistance = Math.min(delta, 180 - delta);
            return angleDistance <= 4 && Math.abs(line.rho - other.rho) <= 10;
          });
          if (!duplicate) lines.push(line);
          if (lines.length >= 40) break;
        }
        const angleDistance = (a, b) => {
          const delta = Math.abs(a - b) % 180;
          return Math.min(delta, 180 - delta);
        };
        const familyA = lines
          .filter((line) => angleDistance(line.angle, dominantAngle) <= 32)
          .slice(0, 16);
        const familyB = lines
          .filter((line) => angleDistance(line.angle, (dominantAngle + 90) % 180) <= 32)
          .slice(0, 16);
        if (familyA.length < 2 || familyB.length < 2) return null;

        const makePairs = (family) => {
          const pairs = [];
          for (let i = 0; i < family.length; i++) {
            for (let j = i + 1; j < family.length; j++) {
              if (angleDistance(family[i].angle, family[j].angle) > 34) continue;
              pairs.push({ first: family[i], second: family[j], votes: family[i].votes + family[j].votes });
            }
          }
          return pairs.sort((a, b) => b.votes - a.votes).slice(0, 100);
        };
        const pairsA = makePairs(familyA);
        const pairsB = makePairs(familyB);
        const intersect = (a, b) => {
          const ar = a.angle * Math.PI / 180;
          const br = b.angle * Math.PI / 180;
          const ax = Math.cos(ar), ay = Math.sin(ar);
          const bx = Math.cos(br), by = Math.sin(br);
          const det = ax * by - ay * bx;
          if (Math.abs(det) < 0.45) return null;
          return {
            x: (a.rho * by - ay * b.rho) / det,
            y: (ax * b.rho - a.rho * bx) / det,
          };
        };
        const polygonArea = (points) => Math.abs(points.reduce((sum, point, i) => {
          const next = points[(i + 1) % points.length];
          return sum + point.x * next.y - next.x * point.y;
        }, 0)) / 2;

        let best = null;
        for (const a of pairsA) {
          for (const b of pairsB) {
            const points = [
              intersect(a.first, b.first),
              intersect(a.second, b.first),
              intersect(a.second, b.second),
              intersect(a.first, b.second),
            ];
            if (points.some((point) => !point)) continue;
            const corners = normalizeQuadOrder(points);
            if (!isConvexQuad(corners)) continue;
            if (corners.some((point) =>
              point.x < -width * 0.04 || point.y < -height * 0.04 ||
              point.x > width * 1.04 || point.y > height * 1.04
            )) continue;
            if (polygonArea(corners) < width * height * 0.055) continue;
            const lengths = corners.map((point, i) =>
              Math.hypot(point.x - corners[(i + 1) % 4].x, point.y - corners[(i + 1) % 4].y)
            );
            if (Math.min(...lengths) < Math.min(width, height) * 0.12) continue;
            const opposingRatio = (lengths[0] + lengths[2]) / Math.max(1, lengths[1] + lengths[3]);
            if (opposingRatio < 0.18 || opposingRatio > 5.5) continue;

            const score = computePerspectiveCheckerScore(gray, width, height, corners);
            if (score > (best ? best.score : 0)) best = { corners, score };
          }
        }
        if (!best || best.score < 0.72) return null;

        let corners = best.corners;
        let score = best.score;
        for (const delta of [3, 1]) {
          let improved = true;
          while (improved) {
            improved = false;
            for (let index = 0; index < 4; index++) {
              for (const [dx, dy] of [[-delta, 0], [delta, 0], [0, -delta], [0, delta]]) {
                const candidate = corners.map((point) => ({ x: point.x, y: point.y }));
                candidate[index].x += dx;
                candidate[index].y += dy;
                if (!isConvexQuad(candidate)) continue;
                const candidateScore = computePerspectiveCheckerScore(gray, width, height, candidate);
                if (candidateScore > score + 0.01) {
                  corners = candidate;
                  score = candidateScore;
                  improved = true;
                }
              }
            }
          }
        }

        const invScale = 1 / scale;
        return {
          autoFound: true,
          perspective: true,
          score,
          corners: corners.map((point) => ({ x: point.x * invScale, y: point.y * invScale })),
        };
      }

      function autoDetectBoardCorners(canvas, allowPerspective = false) {
        const w = canvas.width;
        const h = canvas.height;
        const scale = Math.min(1, 280 / Math.max(w, h));
        const sw = Math.max(64, Math.round(w * scale));
        const sh = Math.max(64, Math.round(h * scale));

        const tmp = document.createElement("canvas");
        tmp.width = sw;
        tmp.height = sh;
        const tctx = tmp.getContext("2d", { willReadFrequently: true });
        tctx.drawImage(canvas, 0, 0, sw, sh);
        const rgba = tctx.getImageData(0, 0, sw, sh).data;

        const gray = new Float32Array(sw * sh);
        for (let i = 0; i < sw * sh; i++) {
          const p = i * 4;
          gray[i] = 0.299 * rgba[p] + 0.587 * rgba[p + 1] + 0.114 * rgba[p + 2];
        }

        // 1D projekce ořezaných hran (odolná proti silným rámům okna)
        const colLine = new Float32Array(sw);
        const rowLine = new Float32Array(sh);
        for (let y = 1; y < sh - 1; y++) {
          const rowOff = y * sw;
          for (let x = 1; x < sw - 1; x++) {
            const dx = Math.abs(gray[rowOff + x + 1] - gray[rowOff + x - 1]);
            const dy = Math.abs(gray[rowOff + sw + x] - gray[rowOff - sw + x]);
            if (dx > 12) colLine[x] += Math.min(30, dx);
            if (dy > 12) rowLine[y] += Math.min(30, dy);
          }
        }
        // Normalizace na průměr
        for (let x = 0; x < sw; x++) colLine[x] /= sh;
        for (let y = 0; y < sh; y++) rowLine[y] /= sw;

        function scoreGrid1D(arr, start, size) {
          const step = size / 8;
          let on = 0;
          let off = 0;
          for (let k = 0; k <= 8; k++) {
            const p = Math.round(start + k * step);
            if (p < 0 || p >= arr.length) return -999;
            let best = arr[p];
            if (p > 0 && arr[p - 1] > best) best = arr[p - 1];
            if (p + 1 < arr.length && arr[p + 1] > best) best = arr[p + 1];
            on += (k === 0 || k === 8 ? 0.7 : 1.0) * best;
          }
          for (let k = 0; k < 8; k++) {
            const m = Math.round(start + (k + 0.5) * step);
            if (m >= 0 && m < arr.length) off += arr[m];
          }
          return on / 8.4 - (off / 8) * 0.78;
        }

        // Hledání čtvercového okna s periodickými 8 poli
        const minSize = Math.round(Math.min(sw, sh) * 0.34);
        const maxSize = Math.min(sw, sh) - 2;
        const stepSize = Math.max(4, Math.round((maxSize - minSize) / 28));

        let candidates = [];
        for (let size = minSize; size <= maxSize; size += stepSize) {
          const xStep = Math.max(2, Math.round(size / 26));
          let bestXs = [];
          for (let x0 = 0; x0 <= sw - size; x0 += xStep) {
            const s = scoreGrid1D(colLine, x0, size);
            if (s > 0.25) bestXs.push({ x0, s });
          }
          bestXs.sort((a, b) => b.s - a.s);
          bestXs = bestXs.slice(0, 4);
          if (bestXs.length === 0) continue;

          let bestYs = [];
          for (let y0 = 0; y0 <= sh - size; y0 += xStep) {
            const s = scoreGrid1D(rowLine, y0, size);
            if (s > 0.25) bestYs.push({ y0, s });
          }
          bestYs.sort((a, b) => b.s - a.s);
          bestYs = bestYs.slice(0, 4);

          for (const bx of bestXs) {
            for (const by of bestYs) {
              candidates.push({ x0: bx.x0, y0: by.y0, size, gScore: bx.s + by.s });
            }
          }
        }

        // Vždy zkontroluj i těsný ořez (pokud uživatel rovnou nahrál oříznutou šachovnici)
        if (Math.abs(sw - sh) / Math.max(sw, sh) < 0.14) {
          const sq = Math.min(sw, sh) - 2;
          candidates.push({
            x0: Math.round((sw - sq) / 2),
            y0: Math.round((sh - sq) / 2),
            size: sq,
            gScore: 10,
          });
        }

        candidates.sort((a, b) => b.gScore - a.gScore);
        candidates = candidates.slice(0, 26);

        let bestCand = null;
        let bestParity = 0;
        for (const cand of candidates) {
          const parity = computeCheckerParityScore(gray, sw, sh, cand.x0, cand.y0, cand.size);
          if (parity > bestParity) {
            bestParity = parity;
            bestCand = cand;
          }
        }

        let axisResult = null;
        // Jemné doladění nejlepšího kandidáta o pár pixelů
        if (bestCand && bestParity > 0.95) {
          let { x0, y0, size } = bestCand;
          for (const delta of [4, 2, 1]) {
            let improved = true;
            while (improved) {
              improved = false;
              const tries = [
                [x0 - delta, y0, size], [x0 + delta, y0, size],
                [x0, y0 - delta, size], [x0, y0 + delta, size],
                [x0, y0, size + delta], [x0, y0, size - delta],
                [x0 - delta, y0 - delta, size + delta * 2],
                [x0 + delta, y0 + delta, size - delta * 2],
              ];
              for (const [tx, ty, ts] of tries) {
                if (tx < 0 || ty < 0 || ts < 60 || tx + ts >= sw || ty + ts >= sh) continue;
                const p = computeCheckerParityScore(gray, sw, sh, tx, ty, ts);
                if (p > bestParity + 0.03) {
                  bestParity = p;
                  x0 = tx; y0 = ty; size = ts;
                  improved = true;
                }
              }
            }
          }

          const inv = 1 / scale;
          axisResult = {
            autoFound: true,
            score: bestParity,
            corners: [
              { x: x0 * inv, y: y0 * inv },
              { x: (x0 + size) * inv, y: y0 * inv },
              { x: (x0 + size) * inv, y: (y0 + size) * inv },
              { x: x0 * inv, y: (y0 + size) * inv },
            ],
          };
          if (!allowPerspective) return axisResult;
        }

        if (allowPerspective) {
          const perspectiveResult = detectPerspectiveBoardCorners(gray, sw, sh, scale);
          if (perspectiveResult && (!axisResult || perspectiveResult.score > axisResult.score + 0.05)) {
            return perspectiveResult;
          }
          if (axisResult) return axisResult;
        }

        // Bezpečný výchozí čtverec uprostřed obrázku pro snadné ruční přetažení
        const sizeDef = Math.min(w, h) * 0.84;
        const dx0 = (w - sizeDef) / 2;
        const dy0 = (h - sizeDef) / 2;
        return {
          autoFound: false,
          score: 0,
          corners: [
            { x: dx0, y: dy0 },
            { x: dx0 + sizeDef, y: dy0 },
            { x: dx0 + sizeDef, y: dy0 + sizeDef },
            { x: dx0, y: dy0 + sizeDef },
          ],
        };
      }

      /* ---- Vykreslení zarovnávacího plátna + lupy ---- */
      function drawAlignCanvas() {
        if (piState.srcW === 0) return;
        const ctx = el.alignCanvas.getContext("2d");
        const w = piState.srcW;
        const h = piState.srcH;
        ctx.clearRect(0, 0, w, h);
        ctx.drawImage(srcCanvas, 0, 0);

        const valid = isConvexQuad(piState.corners);
        piState.lastDetectValid = valid;
        const H = valid ? computeHomography(piState.corners) : null;

        // Ztmavení vnější oblasti mimo zvolený čtyřúhelník
        ctx.save();
        ctx.fillStyle = "rgba(8, 7, 5, 0.52)";
        ctx.beginPath();
        ctx.rect(0, 0, w, h);
        ctx.moveTo(piState.corners[0].x, piState.corners[0].y);
        for (let i = 3; i >= 0; i--) {
          ctx.lineTo(piState.corners[i].x, piState.corners[i].y);
        }
        ctx.closePath();
        ctx.fill("evenodd");
        ctx.restore();

        // Projektivní 8×8 mřížka
        const lineScale = Math.max(1.5, Math.min(w, h) / 420);
        if (H) {
          ctx.save();
          ctx.strokeStyle = "rgba(158, 210, 101, 0.65)";
          ctx.lineWidth = lineScale;
          for (let i = 1; i < 8; i++) {
            const t = i / 8;
            const pA = applyHomography(H, t, 0);
            const pB = applyHomography(H, t, 1);
            ctx.beginPath();
            ctx.moveTo(pA.x, pA.y);
            ctx.lineTo(pB.x, pB.y);
            ctx.stroke();

            const pC = applyHomography(H, 0, t);
            const pD = applyHomography(H, 1, t);
            ctx.beginPath();
            ctx.moveTo(pC.x, pC.y);
            ctx.lineTo(pD.x, pD.y);
            ctx.stroke();
          }
          // Popis dolního okraje (Bílý / Černý dole)
          const midBot = applyHomography(H, 0.5, 0.96);
          ctx.font = `800 ${Math.round(Math.max(14, Math.min(w, h) / 28))}px Inter, sans-serif`;
          ctx.textAlign = "center";
          ctx.textBaseline = "middle";
          ctx.lineWidth = 4;
          ctx.strokeStyle = "rgba(0,0,0,0.75)";
          const bottomTxt = piState.bottomColor === "w" ? "▲ BÍLÝ DOLE (1. řada) ▲" : "▲ ČERNÝ DOLE (8. řada) ▲";
          ctx.strokeText(bottomTxt, midBot.x, midBot.y);
          ctx.fillStyle = "#e6f7d2";
          ctx.fillText(bottomTxt, midBot.x, midBot.y);
          ctx.restore();
        }

        // Vnější obrys čtyřúhelníku
        ctx.save();
        ctx.strokeStyle = valid ? "#9ed265" : "#e05b52";
        ctx.lineWidth = lineScale * 2.1;
        ctx.beginPath();
        ctx.moveTo(piState.corners[0].x, piState.corners[0].y);
        for (let i = 1; i < 4; i++) ctx.lineTo(piState.corners[i].x, piState.corners[i].y);
        ctx.closePath();
        ctx.stroke();
        ctx.restore();

        // 4 úchyty rohů (čitelně očíslované)
        const rHandle = Math.max(14, Math.min(w, h) / 34);
        const cornerLabels = ["1", "2", "3", "4"];
        piState.corners.forEach((p, idx) => {
          const isActive = piState.dragCorner === idx;
          ctx.save();
          ctx.beginPath();
          ctx.arc(p.x, p.y, rHandle * (isActive ? 1.18 : 1), 0, Math.PI * 2);
          ctx.fillStyle = isActive ? "#f5b841" : (valid ? "#8fc556" : "#e05b52");
          ctx.fill();
          ctx.lineWidth = Math.max(2, lineScale * 1.4);
          ctx.strokeStyle = "#141310";
          ctx.stroke();

          ctx.font = `900 ${Math.round(rHandle * 1.05)}px Inter, sans-serif`;
          ctx.fillStyle = "#11160a";
          ctx.textAlign = "center";
          ctx.textBaseline = "middle";
          ctx.fillText(cornerLabels[idx], p.x, p.y + 0.5);
          ctx.restore();
        });

        el.btnDetect.disabled = !valid;
      }

      function updateLoupe(cornerPt, clientX, clientY) {
        const lctx = el.loupe.getContext("2d");
        const size = el.loupe.width;
        const zoom = 3.0;
        const sampleHalf = size / (2 * zoom);

        lctx.fillStyle = "#111";
        lctx.fillRect(0, 0, size, size);
        lctx.imageSmoothingEnabled = false;
        lctx.drawImage(
          srcCanvas,
          cornerPt.x - sampleHalf,
          cornerPt.y - sampleHalf,
          sampleHalf * 2,
          sampleHalf * 2,
          0, 0, size, size
        );

        // Křížek uprostřed lupy
        lctx.strokeStyle = "#9ed265";
        lctx.lineWidth = 1.5;
        lctx.beginPath();
        lctx.moveTo(size / 2, 12); lctx.lineTo(size / 2, size - 12);
        lctx.moveTo(12, size / 2); lctx.lineTo(size - 12, size / 2);
        lctx.stroke();
        lctx.beginPath();
        lctx.arc(size / 2, size / 2, 5, 0, Math.PI * 2);
        lctx.strokeStyle = "#f5b841";
        lctx.stroke();

        const lx = Math.max(10, Math.min(window.innerWidth - size - 10, clientX - size / 2));
        const ly = clientY > size + 40 ? clientY - size - 34 : Math.min(window.innerHeight - size - 10, clientY + 34);
        el.loupe.style.left = `${lx}px`;
        el.loupe.style.top = `${ly}px`;
        el.loupe.classList.remove("hidden");
      }

      function clientToSrcPoint(ev) {
        const rect = el.alignCanvas.getBoundingClientRect();
        return {
          x: Math.max(0, Math.min(piState.srcW, ((ev.clientX - rect.left) / rect.width) * piState.srcW)),
          y: Math.max(0, Math.min(piState.srcH, ((ev.clientY - rect.top) / rect.height) * piState.srcH)),
        };
      }

      el.alignCanvas.addEventListener("pointerdown", (ev) => {
        if (piState.srcW === 0) return;
        const pt = clientToSrcPoint(ev);
        const rect = el.alignCanvas.getBoundingClientRect();
        const hitRadius = (44 / Math.max(1, rect.width)) * piState.srcW;
        let bestIdx = -1;
        let bestDist = hitRadius;
        for (let i = 0; i < 4; i++) {
          const d = Math.hypot(piState.corners[i].x - pt.x, piState.corners[i].y - pt.y);
          if (d < bestDist) {
            bestDist = d;
            bestIdx = i;
          }
        }
        if (bestIdx !== -1) {
          piState.dragCorner = bestIdx;
          piState.dragPointerId = ev.pointerId;
          try { el.alignCanvas.setPointerCapture(ev.pointerId); } catch (err) {}
          drawAlignCanvas();
          updateLoupe(piState.corners[bestIdx], ev.clientX, ev.clientY);
        }
      });

      el.alignCanvas.addEventListener("pointermove", (ev) => {
        if (piState.dragCorner === -1 || ev.pointerId !== piState.dragPointerId) return;
        const pt = clientToSrcPoint(ev);
        piState.corners[piState.dragCorner] = pt;
        drawAlignCanvas();
        updateLoupe(pt, ev.clientX, ev.clientY);
      });

      function endCornerDrag(ev) {
        if (piState.dragCorner === -1 || ev.pointerId !== piState.dragPointerId) return;
        try { el.alignCanvas.releasePointerCapture(ev.pointerId); } catch (err) {}
        piState.dragCorner = -1;
        piState.dragPointerId = null;
        el.loupe.classList.add("hidden");
        drawAlignCanvas();
      }
      el.alignCanvas.addEventListener("pointerup", endCornerDrag);
      el.alignCanvas.addEventListener("pointercancel", endCornerDrag);

      /* =========================================================================
         14. LOKÁLNÍ OFFLINE ROZPOZNÁNÍ FIGUREK (šablony + geometrie + omezení)
         ========================================================================= */
      const TEMPLATE_SIZE = 32;
      const pieceTemplates = []; // [{ type: 'P'|'N'|'B'|'R'|'Q'|'K', mirror: bool, family: string, maskVec, edgeVec, bboxMask, geom }]

      function computeSobelMap(gray, size) {
        const out = new Float32Array(size * size);
        for (let y = 1; y < size - 1; y++) {
          const r0 = (y - 1) * size;
          const r1 = y * size;
          const r2 = (y + 1) * size;
          for (let x = 1; x < size - 1; x++) {
            const gx = -gray[r0 + x - 1] + gray[r0 + x + 1] - 2 * gray[r1 + x - 1] + 2 * gray[r1 + x + 1] - gray[r2 + x - 1] + gray[r2 + x + 1];
            const gy = -gray[r0 + x - 1] - 2 * gray[r0 + x] - gray[r0 + x + 1] + gray[r2 + x - 1] + 2 * gray[r2 + x] + gray[r2 + x + 1];
            out[r1 + x] = Math.hypot(gx, gy);
          }
        }
        return out;
      }

      function normalizeVec(arr) {
        let sum = 0;
        for (let i = 0; i < arr.length; i++) sum += arr[i];
        const mean = sum / arr.length;
        let sq = 0;
        const out = new Float32Array(arr.length);
        for (let i = 0; i < arr.length; i++) {
          const v = arr[i] - mean;
          out[i] = v;
          sq += v * v;
        }
        const norm = Math.sqrt(sq) || 1;
        for (let i = 0; i < arr.length; i++) out[i] /= norm;
        return out;
      }

      function dotVec(a, b) {
        let s = 0;
        for (let i = 0; i < a.length; i++) s += a[i] * b[i];
        return s;
      }

      function extractMaskDescriptors(mask, size) {
        // Najít těsný bounding box siluety
        let minX = size, minY = size, maxX = -1, maxY = -1, area = 0;
        let leftMass = 0, rightMass = 0;
        for (let y = 0; y < size; y++) {
          for (let x = 0; x < size; x++) {
            const v = mask[y * size + x];
            if (v > 0.35) {
              area++;
              if (x < minX) minX = x;
              if (x > maxX) maxX = x;
              if (y < minY) minY = y;
              if (y > maxY) maxY = y;
              if (x < size / 2) leftMass += v;
              else rightMass += v;
            }
          }
        }
        if (maxX < minX || area < 4) {
          return {
            height: 0, width: 0, areaFrac: 0, aspect: 1,
            bandW: [0, 0, 0, 0], asym: 0, bboxMask: new Float32Array(28 * 28),
          };
        }

        const bw = maxX - minX + 1;
        const bh = maxY - minY + 1;

        // Šířky ve 4 vertikálních pásmech (shora dolů)
        const bandW = [0, 0, 0, 0];
        for (let b = 0; b < 4; b++) {
          const yA = minY + Math.floor((b * bh) / 4);
          const yB = Math.max(yA + 1, minY + Math.floor(((b + 1) * bh) / 4));
          let rowSum = 0;
          let rows = 0;
          for (let y = yA; y < yB && y < size; y++) {
            let lx = size, rx = -1;
            for (let x = minX; x <= maxX; x++) {
              if (mask[y * size + x] > 0.35) {
                if (x < lx) lx = x;
                if (x > rx) rx = x;
              }
            }
            if (rx >= lx) rowSum += (rx - lx + 1) / size;
            rows++;
          }
          bandW[b] = rows > 0 ? rowSum / rows : 0;
        }

        // Horizontální asymetrie vůči středu těsného boxu
        const midX = (minX + maxX) / 2;
        let symDiff = 0;
        let symTotal = 0;
        for (let y = minY; y <= maxY; y++) {
          for (let dx = 0; dx <= Math.ceil(bw / 2); dx++) {
            const xL = Math.round(midX - dx);
            const xR = Math.round(midX + dx);
            const vL = xL >= 0 && xL < size ? mask[y * size + xL] : 0;
            const vR = xR >= 0 && xR < size ? mask[y * size + xR] : 0;
            symDiff += Math.abs(vL - vR);
            symTotal += vL + vR;
          }
        }
        const asym = symTotal > 0 ? symDiff / symTotal : 0;

        // Resample těsného bounding boxu do 28×28 se zachováním poměru stran
        const outSz = 28;
        const bboxMask = new Float32Array(outSz * outSz);
        const fit = (outSz - 2) / Math.max(bw, bh);
        const dstW = bw * fit;
        const dstH = bh * fit;
        const offX = (outSz - dstW) / 2;
        const offY = (outSz - dstH) / 2;
        for (let dy = 0; dy < outSz; dy++) {
          for (let dx = 0; dx < outSz; dx++) {
            const sx = minX + (dx - offX) / fit;
            const sy = minY + (dy - offY) / fit;
            if (sx >= minX - 0.5 && sx <= maxX + 0.5 && sy >= minY - 0.5 && sy <= maxY + 0.5) {
              const ix = Math.max(0, Math.min(size - 1, Math.round(sx)));
              const iy = Math.max(0, Math.min(size - 1, Math.round(sy)));
              bboxMask[dy * outSz + dx] = mask[iy * size + ix];
            }
          }
        }

        return {
          height: bh / size,
          width: bw / size,
          areaFrac: area / (size * size),
          aspect: bw / bh,
          bandW,
          asym,
          bboxMask: normalizeVec(bboxMask),
        };
      }

      function registerTemplateCanvas(type, canvas, family, allowMirror) {
        const ctx = canvas.getContext("2d", { willReadFrequently: true });
        const img = ctx.getImageData(0, 0, TEMPLATE_SIZE, TEMPLATE_SIZE).data;
        const baseMask = new Float32Array(TEMPLATE_SIZE * TEMPLATE_SIZE);
        for (let i = 0; i < baseMask.length; i++) {
          baseMask[i] = img[i * 4 + 3] / 255;
        }
        const addVariant = (maskArr, mirror) => {
          const edge = computeSobelMap(maskArr, TEMPLATE_SIZE);
          const geom = extractMaskDescriptors(maskArr, TEMPLATE_SIZE);
          pieceTemplates.push({
            type,
            mirror,
            family,
            maskVec: normalizeVec(maskArr),
            edgeVec: normalizeVec(edge),
            geom,
          });
        };
        addVariant(baseMask, false);
        if (allowMirror) {
          const mir = new Float32Array(TEMPLATE_SIZE * TEMPLATE_SIZE);
          for (let y = 0; y < TEMPLATE_SIZE; y++) {
            for (let x = 0; x < TEMPLATE_SIZE; x++) {
              mir[y * TEMPLATE_SIZE + (TEMPLATE_SIZE - 1 - x)] = baseMask[y * TEMPLATE_SIZE + x];
            }
          }
          addVariant(mir, true);
        }
      }

      function drawClassicPieceSilhouette(ctx, type, s) {
        ctx.clearRect(0, 0, s, s);
        ctx.fillStyle = "#000";
        ctx.beginPath();
        const k = s / 45;
        if (type === "P") {
          ctx.arc(22.5 * k, 13 * k, 4.4 * k, 0, Math.PI * 2);
          ctx.fill();
          ctx.beginPath();
          ctx.moveTo(16.5 * k, 21.5 * k);
          ctx.quadraticCurveTo(22.5 * k, 15.5 * k, 28.5 * k, 21.5 * k);
          ctx.quadraticCurveTo(27.5 * k, 25 * k, 25.2 * k, 26.5 * k);
          ctx.quadraticCurveTo(32.5 * k, 31 * k, 34 * k, 39.5 * k);
          ctx.lineTo(11 * k, 39.5 * k);
          ctx.quadraticCurveTo(12.5 * k, 31 * k, 19.8 * k, 26.5 * k);
          ctx.quadraticCurveTo(17.5 * k, 25 * k, 16.5 * k, 21.5 * k);
          ctx.closePath();
          ctx.fill();
        } else if (type === "R") {
          // Věž: ploché cimbuří + tělo + základna
          ctx.fillRect(11 * k, 9 * k, 4.5 * k, 5.5 * k);
          ctx.fillRect(20.2 * k, 9 * k, 4.6 * k, 5.5 * k);
          ctx.fillRect(29.5 * k, 9 * k, 4.5 * k, 5.5 * k);
          ctx.fillRect(11 * k, 12.5 * k, 23 * k, 4.5 * k);
          ctx.fillRect(14 * k, 16 * k, 17 * k, 15 * k);
          ctx.fillRect(11.5 * k, 31 * k, 22 * k, 4.5 * k);
          ctx.fillRect(9 * k, 35.5 * k, 27 * k, 4 * k);
        } else if (type === "N") {
          // Jezdec: výrazná asymetrická hlava
          ctx.moveTo(14 * k, 39.5 * k);
          ctx.lineTo(36.5 * k, 39.5 * k);
          ctx.quadraticCurveTo(37 * k, 20 * k, 24.5 * k, 10.5 * k);
          ctx.lineTo(22 * k, 7.5 * k);
          ctx.lineTo(18.5 * k, 11 * k);
          ctx.quadraticCurveTo(10 * k, 16 * k, 7.5 * k, 23.5 * k);
          ctx.quadraticCurveTo(6.5 * k, 27.5 * k, 11.5 * k, 27.5 * k);
          ctx.quadraticCurveTo(15.5 * k, 27.5 * k, 18 * k, 24 * k);
          ctx.quadraticCurveTo(21 * k, 25 * k, 14 * k, 39.5 * k);
          ctx.closePath();
          ctx.fill();
        } else if (type === "B") {
          // Střelec: špičatá mitra + kulička + límec + podstavec
          ctx.arc(22.5 * k, 8.2 * k, 2.7 * k, 0, Math.PI * 2);
          ctx.fill();
          ctx.beginPath();
          ctx.moveTo(22.5 * k, 10.5 * k);
          ctx.quadraticCurveTo(32 * k, 19 * k, 27.5 * k, 28 * k);
          ctx.quadraticCurveTo(31 * k, 31 * k, 31.5 * k, 34 * k);
          ctx.lineTo(36 * k, 39 * k);
          ctx.lineTo(9 * k, 39 * k);
          ctx.lineTo(13.5 * k, 34 * k);
          ctx.quadraticCurveTo(14 * k, 31 * k, 17.5 * k, 28 * k);
          ctx.quadraticCurveTo(13 * k, 19 * k, 22.5 * k, 10.5 * k);
          ctx.closePath();
          ctx.fill();
        } else if (type === "Q") {
          // Dáma: široká koruna s 5 cípy
          const tips = [[6.5, 13], [14, 9.5], [22.5, 8], [31, 9.5], [38.5, 13]];
          tips.forEach(([tx, ty]) => {
            ctx.beginPath();
            ctx.arc(tx * k, ty * k, 2.5 * k, 0, Math.PI * 2);
            ctx.fill();
          });
          ctx.beginPath();
          ctx.moveTo(6.5 * k, 14 * k);
          ctx.lineTo(12 * k, 27 * k);
          ctx.lineTo(14 * k, 10.5 * k);
          ctx.lineTo(18 * k, 25 * k);
          ctx.lineTo(22.5 * k, 9 * k);
          ctx.lineTo(27 * k, 25 * k);
          ctx.lineTo(31 * k, 10.5 * k);
          ctx.lineTo(33 * k, 27 * k);
          ctx.lineTo(38.5 * k, 14 * k);
          ctx.lineTo(35 * k, 31.5 * k);
          ctx.lineTo(34 * k, 39 * k);
          ctx.lineTo(11 * k, 39 * k);
          ctx.lineTo(10 * k, 31.5 * k);
          ctx.closePath();
          ctx.fill();
        } else if (type === "K") {
          // Král: křížek nahoře + široké boční laloky koruny
          ctx.fillRect(20.7 * k, 5 * k, 3.6 * k, 8.5 * k);
          ctx.fillRect(17.5 * k, 7.2 * k, 10 * k, 3.3 * k);
          ctx.beginPath();
          ctx.moveTo(11 * k, 39 * k);
          ctx.lineTo(34 * k, 39 * k);
          ctx.lineTo(34.5 * k, 31 * k);
          ctx.quadraticCurveTo(42.5 * k, 23 * k, 35.5 * k, 17.5 * k);
          ctx.quadraticCurveTo(30 * k, 15 * k, 25.5 * k, 21 * k);
          ctx.quadraticCurveTo(28 * k, 13 * k, 22.5 * k, 12.2 * k);
          ctx.quadraticCurveTo(17 * k, 13 * k, 19.5 * k, 21 * k);
          ctx.quadraticCurveTo(15 * k, 15 * k, 9.5 * k, 17.5 * k);
          ctx.quadraticCurveTo(2.5 * k, 23 * k, 10.5 * k, 31 * k);
          ctx.closePath();
          ctx.fill();
        }
      }

      let baseTemplatesReady = false;
      function ensureTemplatesReady() {
        if (baseTemplatesReady) return;
        baseTemplatesReady = true;
        const c = document.createElement("canvas");
        c.width = TEMPLATE_SIZE;
        c.height = TEMPLATE_SIZE;
        const ctx = c.getContext("2d", { willReadFrequently: true });
        ["P", "R", "N", "B", "Q", "K"].forEach((t) => {
          drawClassicPieceSilhouette(ctx, t, TEMPLATE_SIZE);
          registerTemplateCanvas(t, c, "classic", t === "N");
        });
      }

      function preloadSvgTemplatesAsync() {
        if (piState.svgTemplatesReady || typeof PIECE_SVGS === "undefined") return;
        piState.svgTemplatesReady = true;
        ["P", "R", "N", "B", "Q", "K"].forEach((t) => {
          const svgStr = PIECE_SVGS["b" + t];
          if (!svgStr) return;
          const img = new Image();
          img.onload = () => {
            try {
              const c = document.createElement("canvas");
              c.width = TEMPLATE_SIZE;
              c.height = TEMPLATE_SIZE;
              const ctx = c.getContext("2d", { willReadFrequently: true });
              ctx.clearRect(0, 0, TEMPLATE_SIZE, TEMPLATE_SIZE);
              ctx.drawImage(img, 0, 0, TEMPLATE_SIZE, TEMPLATE_SIZE);
              // Test čtení (ošetření bezpečnosti)
              ctx.getImageData(0, 0, 1, 1);
              registerTemplateCanvas(t, c, "appSvg", t === "N");
            } catch (err) {}
          };
          img.src = "data:image/svg+xml;charset=utf-8," + encodeURIComponent(svgStr);
        });
      }

      function medianVal(arr) {
        if (arr.length === 0) return 0;
        const s = arr.slice().sort((a, b) => a - b);
        const m = s.length >> 1;
        return s.length & 1 ? s[m] : (s[m - 1] + s[m]) / 2;
      }

      function percentileVal(sortedArr, p) {
        if (sortedArr.length === 0) return 0;
        const idx = Math.max(0, Math.min(sortedArr.length - 1, Math.floor(p * (sortedArr.length - 1))));
        return sortedArr[idx];
      }

      function largestConnectedMask(mask, size, minCoord, maxCoord) {
        const visited = new Uint8Array(mask.length);
        const stack = new Int32Array(mask.length);
        const component = new Int32Array(mask.length);
        let largest = new Int32Array(0);

        for (let y = minCoord; y < maxCoord; y++) {
          for (let x = minCoord; x < maxCoord; x++) {
            const start = y * size + x;
            if (!mask[start] || visited[start]) continue;

            let top = 0;
            let componentSize = 0;
            stack[top++] = start;
            visited[start] = 1;
            while (top > 0) {
              const idx = stack[--top];
              component[componentSize++] = idx;
              const px = idx % size;
              const py = Math.floor(idx / size);
              for (let dy = -1; dy <= 1; dy++) {
                for (let dx = -1; dx <= 1; dx++) {
                  if (dx === 0 && dy === 0) continue;
                  const nx = px + dx;
                  const ny = py + dy;
                  if (nx < minCoord || nx >= maxCoord || ny < minCoord || ny >= maxCoord) continue;
                  const next = ny * size + nx;
                  if (mask[next] && !visited[next]) {
                    visited[next] = 1;
                    stack[top++] = next;
                  }
                }
              }
            }

            if (componentSize > largest.length) largest = component.slice(0, componentSize);
          }
        }

        const result = new Uint8Array(mask.length);
        for (let i = 0; i < largest.length; i++) result[largest[i]] = 1;
        return result;
      }

      function analyzeWarpedBoard() {
        ensureTemplatesReady();
        const imgData = warpedCtx.getImageData(0, 0, WARP_SIZE, WARP_SIZE).data;

        // 1) Odhad barvy světlých a tmavých polí z rohových plošek všech 64 polí
        const cornerPatches = [];
        const evenR = [], evenG = [], evenB = [], oddR = [], oddG = [], oddB = [];
        const bgNoises = [];

        for (let r = 0; r < 8; r++) {
          for (let c = 0; c < 8; c++) {
            const rs = [], gs = [], bs = [], lums = [];
            const ox = c * SQ_PX;
            const oy = r * SQ_PX;
            const patches = [
              [2, 7, 2, 7], [56, 61, 2, 7], [2, 7, 56, 61], [56, 61, 56, 61],
            ];
            for (const [x0, x1, y0, y1] of patches) {
              for (let y = y0; y <= y1; y++) {
                for (let x = x0; x <= x1; x++) {
                  const idx = ((oy + y) * WARP_SIZE + (ox + x)) * 4;
                  const R = imgData[idx], G = imgData[idx + 1], B = imgData[idx + 2];
                  rs.push(R); gs.push(G); bs.push(B);
                  lums.push(0.299 * R + 0.587 * G + 0.114 * B);
                }
              }
            }
            const mr = medianVal(rs), mg = medianVal(gs), mb = medianVal(bs);
            const ml = 0.299 * mr + 0.587 * mg + 0.114 * mb;
            const stdL = Math.sqrt(lums.reduce((s, v) => s + (v - ml) * (v - ml), 0) / Math.max(1, lums.length));
            bgNoises.push(stdL);
            cornerPatches.push({ r: mr, g: mg, b: mb, lum: ml, stdL });
            if (((r + c) & 1) === 0) { evenR.push(mr); evenG.push(mg); evenB.push(mb); }
            else { oddR.push(mr); oddG.push(mg); oddB.push(mb); }
          }
        }

        const evenBg = { r: medianVal(evenR), g: medianVal(evenG), b: medianVal(evenB) };
        const oddBg = { r: medianVal(oddR), g: medianVal(oddG), b: medianVal(oddB) };
        evenBg.lum = 0.299 * evenBg.r + 0.587 * evenBg.g + 0.114 * evenBg.b;
        oddBg.lum = 0.299 * oddBg.r + 0.587 * oddBg.g + 0.114 * oddBg.b;

        bgNoises.sort((a, b) => a - b);
        const medianBgNoise = percentileVal(bgNoises, 0.35);

        // Automatické rozhodnutí, zda jde o ostrý 2D screenshot nebo reálnou fotku
        const effectiveMode = piState.srcMode === "auto"
          ? (medianBgNoise < 4.5 ? "screen" : "real")
          : piState.srcMode;
        piState.detectedMode = effectiveMode;

        const sqInfo = [];

        // 2) Analýza každé z 64 buněk (obsazenost, maska figurky, jas vnitřku)
        for (let r = 0; r < 8; r++) {
          for (let c = 0; c < 8; c++) {
            const ox = c * SQ_PX;
            const oy = r * SQ_PX;
            const local = cornerPatches[r * 8 + c];
            const globalRef = ((r + c) & 1) === 0 ? evenBg : oddBg;

            // V reálné fotce dáváme přednost lokální barvě rohů kvůli stínům
            const useLocalW = effectiveMode === "real"
              ? (local.stdL < 22 ? 0.82 : 0.45)
              : (local.stdL < 12 ? 0.72 : 0.25);
            const bgR = local.r * useLocalW + globalRef.r * (1 - useLocalW);
            const bgG = local.g * useLocalW + globalRef.g * (1 - useLocalW);
            const bgB = local.b * useLocalW + globalRef.b * (1 - useLocalW);

            const gray = new Float32Array(SQ_PX * SQ_PX);
            const diffMap = new Float32Array(SQ_PX * SQ_PX);

            for (let y = 0; y < SQ_PX; y++) {
              for (let x = 0; x < SQ_PX; x++) {
                const idx = ((oy + y) * WARP_SIZE + (ox + x)) * 4;
                const R = imgData[idx], G = imgData[idx + 1], B = imgData[idx + 2];
                const lum = 0.299 * R + 0.587 * G + 0.114 * B;
                gray[y * SQ_PX + x] = lum;
                diffMap[y * SQ_PX + x] = Math.hypot((R - bgR) * 0.96, (G - bgG) * 1.04, (B - bgB) * 0.88);
              }
            }

            const sobel = computeSobelMap(gray, SQ_PX);

            // Dynamické prahy vůči šumu pozadí
            const colorThresh = Math.max(effectiveMode === "screen" ? 26 : 30, medianBgNoise * 3.4 + 14);
            const edgeThresh = Math.max(effectiveMode === "screen" ? 58 : 72, medianBgNoise * 6.5 + 32);

            const rawMask = new Uint8Array(SQ_PX * SQ_PX);
            let coreDiffSum = 0;
            let coreEdgeCount = 0;
            let coreRawCount = 0;
            let corePixels = 0;

            for (let y = 5; y < SQ_PX - 5; y++) {
              for (let x = 5; x < SQ_PX - 5; x++) {
                const i = y * SQ_PX + x;
                const isDiff = diffMap[i] > colorThresh;
                const isEdge = sobel[i] > edgeThresh;
                if (isDiff || isEdge) rawMask[i] = 1;

                if (x >= 12 && x <= 51 && y >= 12 && y <= 51) {
                  corePixels++;
                  coreDiffSum += Math.min(120, diffMap[i]);
                  if (isEdge) coreEdgeCount++;
                  if (isDiff || isEdge) coreRawCount++;
                }
              }
            }

            // Odstranění izolovaného šumu (3×3 podpora >= 3)
            const cleanMask = new Uint8Array(SQ_PX * SQ_PX);
            for (let y = 6; y < SQ_PX - 6; y++) {
              for (let x = 6; x < SQ_PX - 6; x++) {
                const i = y * SQ_PX + x;
                if (!rawMask[i]) continue;
                let nbr = 0;
                for (let dy = -1; dy <= 1; dy++) {
                  for (let dx = -1; dx <= 1; dx++) {
                    nbr += rawMask[(y + dy) * SQ_PX + (x + dx)];
                  }
                }
                if (nbr >= 3) cleanMask[i] = 1;
              }
            }

            // Vyplnit jen největší souvislou siluetu, aby šum nespojoval celou řadu.
            const pieceMask = largestConnectedMask(cleanMask, SQ_PX, 6, SQ_PX - 6);
            const filledMask = new Uint8Array(SQ_PX * SQ_PX);
            let filledArea = 0;
            for (let y = 6; y < SQ_PX - 6; y++) {
              let first = -1, last = -1;
              for (let x = 6; x < SQ_PX - 6; x++) {
                if (pieceMask[y * SQ_PX + x]) {
                  if (first === -1) first = x;
                  last = x;
                }
              }
              if (first !== -1 && last - first >= 3 && last - first <= 50) {
                for (let x = first; x <= last; x++) {
                  filledMask[y * SQ_PX + x] = 1;
                  filledArea++;
                }
              }
            }

            const coreDiffMean = coreDiffSum / Math.max(1, corePixels);
            const coreEdgeFrac = coreEdgeCount / Math.max(1, corePixels);
            const coreRawFrac = coreRawCount / Math.max(1, corePixels);

            // Složené skóre obsazenosti pole
            const occScore =
              Math.min(2.5, coreEdgeFrac / (effectiveMode === "screen" ? 0.08 : 0.11)) * 0.48 +
              Math.min(2.5, coreRawFrac / 0.24) * 0.34 +
              Math.min(2.5, coreDiffMean / 28) * 0.18;

            sqInfo.push({
              r, c,
              gray, sobel, cleanMask, filledMask,
              filledArea,
              coreEdgeFrac,
              coreRawFrac,
              coreDiffMean,
              occScore,
              occupied: false,
              occConf: 0,
              color: null,
              colorMetric: 0,
              brightFrac: 0,
              darkFrac: 0,
              scores: null,
              bestType: "",
              uncertain: false,
            });
          }
        }

        // 3) Adaptivní práh obsazenosti
        const occFloor = effectiveMode === "screen" ? 0.56 : 0.72;
        const sortedOcc = sqInfo.map((s) => s.occScore).sort((a, b) => a - b);
        let maxGap = 0;
        let gapThresh = occFloor;
        for (let i = 0; i < sortedOcc.length - 1; i++) {
          if (sortedOcc[i] > occFloor * 0.55 && sortedOcc[i + 1] < occFloor * 1.95) {
            const g = sortedOcc[i + 1] - sortedOcc[i];
            if (g > maxGap) {
              maxGap = g;
              gapThresh = (sortedOcc[i] + sortedOcc[i + 1]) / 2;
            }
          }
        }
        const finalOccThresh = maxGap > 0.22
          ? Math.max(occFloor * 0.85, Math.min(occFloor * 1.45, gapThresh))
          : occFloor;

        const occupiedSquares = [];
        for (const s of sqInfo) {
          const isOcc = s.occScore >= finalOccThresh && s.coreEdgeFrac > 0.025 && s.filledArea > 120;
          s.occupied = isOcc;
          s.occConf = Math.min(1, Math.abs(s.occScore - finalOccThresh) / 0.35);
          if (isOcc) {
            // 4) Extrakce jasu vnitřních pixelů figurky (bez obrysu)
            const intLums = [];
            for (let y = 8; y < SQ_PX - 8; y++) {
              for (let x = 8; x < SQ_PX - 8; x++) {
                const i = y * SQ_PX + x;
                if (!s.filledMask[i]) continue;
                // Lehká eroze: ignorovat okraj obrysu
                if (
                  s.filledMask[i - 1] && s.filledMask[i + 1] &&
                  s.filledMask[i - SQ_PX] && s.filledMask[i + SQ_PX]
                ) {
                  intLums.push(s.gray[i]);
                }
              }
            }
            if (intLums.length < 25) {
              for (let i = 0; i < s.filledMask.length; i++) {
                if (s.filledMask[i]) intLums.push(s.gray[i]);
              }
            }
            intLums.sort((a, b) => a - b);
            const p65 = percentileVal(intLums, 0.65);
            const med = percentileVal(intLums, 0.50);
            const brightCnt = intLums.filter((v) => v > 165).length;
            const darkCnt = intLums.filter((v) => v < 95).length;
            s.brightFrac = brightCnt / Math.max(1, intLums.length);
            s.darkFrac = darkCnt / Math.max(1, intLums.length);
            // Kombinovaná metrika odolná vůči tmavé kresbě uvnitř bílých figur
            s.colorMetric = effectiveMode === "screen"
              ? (p65 * 0.65 + med * 0.35 + (s.brightFrac - s.darkFrac) * 40)
              : (p65 * 0.55 + med * 0.45);
            occupiedSquares.push(s);
          }
        }

        // Adaptivní práh pro rozlišení Bílá vs Černá figurka (1D separace dvou shluků)
        const boardLuminance = (evenBg.lum + oddBg.lum) / 2;
        let colorThresh = Math.max(40, Math.min(215, boardLuminance));
        if (occupiedSquares.length >= 4) {
          const metrics = occupiedSquares.map((s) => s.colorMetric).sort((a, b) => a - b);
          const low = percentileVal(metrics, 0.15);
          const high = percentileVal(metrics, 0.85);
          if (high - low > 55) {
            // 1D k-means (5 iterací)
            let c1 = low, c2 = high;
            for (let it = 0; it < 5; it++) {
              const g1 = [], g2 = [];
              for (const v of metrics) {
                if (Math.abs(v - c1) <= Math.abs(v - c2)) g1.push(v);
                else g2.push(v);
              }
              if (g1.length) c1 = g1.reduce((a, b) => a + b, 0) / g1.length;
              if (g2.length) c2 = g2.reduce((a, b) => a + b, 0) / g2.length;
            }
            const mid = (c1 + c2) / 2;
            colorThresh = mid * 0.72 + (effectiveMode === "screen" ? 132 : 122) * 0.28;
          }
        }

        // Maximální plocha figurky na desce (pro relativní měřítko u reálných fotek)
        const maxArea = occupiedSquares.reduce((m, s) => Math.max(m, s.filledArea), 1);

        // 5) Klasifikace typu figurky (P, N, B, R, Q, K)
        for (const s of occupiedSquares) {
          s.color = s.colorMetric >= colorThresh ? "w" : "b";
          const colorMargin = Math.abs(s.colorMetric - colorThresh);

          if (effectiveMode === "screen") {
            // Downsampling vyplněné masky a Sobel hran na 32×32
            const m32 = new Float32Array(TEMPLATE_SIZE * TEMPLATE_SIZE);
            const e32 = new Float32Array(TEMPLATE_SIZE * TEMPLATE_SIZE);
            for (let y = 0; y < TEMPLATE_SIZE; y++) {
              const sy0 = y * 2;
              for (let x = 0; x < TEMPLATE_SIZE; x++) {
                const sx0 = x * 2;
                m32[y * TEMPLATE_SIZE + x] =
                  (s.filledMask[sy0 * SQ_PX + sx0] +
                    s.filledMask[sy0 * SQ_PX + sx0 + 1] +
                    s.filledMask[(sy0 + 1) * SQ_PX + sx0] +
                    s.filledMask[(sy0 + 1) * SQ_PX + sx0 + 1]) * 0.25;
                e32[y * TEMPLATE_SIZE + x] =
                  (s.sobel[sy0 * SQ_PX + sx0] +
                    s.sobel[sy0 * SQ_PX + sx0 + 1] +
                    s.sobel[(sy0 + 1) * SQ_PX + sx0] +
                    s.sobel[(sy0 + 1) * SQ_PX + sx0 + 1]) * 0.25;
              }
            }
            const maskVec = normalizeVec(m32);
            const edgeVec = normalizeVec(e32);
            const geom = extractMaskDescriptors(m32, TEMPLATE_SIZE);

            const typeScores = { P: -9, R: -9, N: -9, B: -9, Q: -9, K: -9 };
            for (const tpl of pieceTemplates) {
              const mCorr = dotVec(maskVec, tpl.maskVec);
              const eCorr = dotVec(edgeVec, tpl.edgeVec);
              const bCorr = dotVec(geom.bboxMask, tpl.geom.bboxMask);

              // Geometrická podobnost (výška, šířkové pásma, asymetrie)
              const hDiff = Math.abs(geom.height - tpl.geom.height);
              const aDiff = Math.abs(geom.asym - tpl.geom.asym);
              let bandDiff = 0;
              for (let k = 0; k < 4; k++) bandDiff += Math.abs(geom.bandW[k] - tpl.geom.bandW[k]);
              const gScore = 1 - (hDiff * 1.6 + aDiff * 1.1 + bandDiff * 0.55);

              const total = mCorr * 0.34 + eCorr * 0.24 + bCorr * 0.28 + gScore * 0.14;
              if (total > typeScores[tpl.type]) typeScores[tpl.type] = total;
            }

            // Jemná korekce pro typické vlastnosti figur (pěšec je nejmenší, jezdec asymetrický)
            if (geom.asym > 0.19) typeScores.N += 0.08;
            if (geom.height < 0.66 && geom.areaFrac < 0.26) typeScores.P += 0.06;
            if (geom.bandW[0] > 0.44 && geom.height >= 0.66) typeScores.Q += 0.04;

            s.scores = typeScores;
            const ranked = Object.entries(typeScores).sort((a, b) => b[1] - a[1]);
            s.bestType = ranked[0][0];
            const margin = ranked[0][1] - ranked[1][1];
            s.uncertain = margin < 0.045 || colorMargin < 18 || s.occConf < 0.35;
          } else {
            // Reálná šachovnice focená seshora (odhad podle velikosti, protažení a tvaru korunky)
            const relArea = s.filledArea / maxArea;
            let sumX = 0, sumY = 0, cnt = 0;
            let perim = 0;
            for (let y = 6; y < SQ_PX - 6; y++) {
              for (let x = 6; x < SQ_PX - 6; x++) {
                const i = y * SQ_PX + x;
                if (s.filledMask[i]) {
                  sumX += x; sumY += y; cnt++;
                  if (!s.filledMask[i - 1] || !s.filledMask[i + 1] || !s.filledMask[i - SQ_PX] || !s.filledMask[i + SQ_PX]) {
                    perim++;
                  }
                }
              }
            }
            const cx = sumX / Math.max(1, cnt);
            const cy = sumY / Math.max(1, cnt);
            let cxx = 0, cyy = 0, cxy = 0;
            for (let y = 6; y < SQ_PX - 6; y++) {
              for (let x = 6; x < SQ_PX - 6; x++) {
                if (s.filledMask[y * SQ_PX + x]) {
                  const dx = x - cx, dy = y - cy;
                  cxx += dx * dx; cyy += dy * dy; cxy += dx * dy;
                }
              }
            }
            cxx /= Math.max(1, cnt); cyy /= Math.max(1, cnt); cxy /= Math.max(1, cnt);
            const trace = cxx + cyy;
            const disc = Math.sqrt(Math.max(0, (cxx - cyy) * (cxx - cyy) + 4 * cxy * cxy));
            const l1 = Math.max(1e-3, (trace + disc) / 2);
            const l2 = Math.max(1e-3, (trace - disc) / 2);
            const elongation = l1 / l2;
            const circularity = (4 * Math.PI * cnt) / Math.max(1, perim * perim);

            const scores = {
              P: (1 - Math.abs(relArea - 0.42)) * 1.1 + (circularity > 0.68 ? 0.15 : 0),
              R: (1 - Math.abs(relArea - 0.66)) * 0.85 + (circularity > 0.65 ? 0.1 : 0),
              B: (1 - Math.abs(relArea - 0.62)) * 0.82,
              N: (elongation > 1.38 ? 0.95 + Math.min(0.3, (elongation - 1.38) * 0.5) : 0.4) + (1 - Math.abs(relArea - 0.68)) * 0.25,
              Q: (1 - Math.abs(relArea - 0.88)) * 0.95 + (circularity < 0.7 ? 0.12 : 0),
              K: (1 - Math.abs(relArea - 0.96)) * 0.92,
            };
            s.scores = scores;
            const ranked = Object.entries(scores).sort((a, b) => b[1] - a[1]);
            s.bestType = ranked[0][0];
            // U reálných fotek seshora vždy označíme figurky ke kontrole (kromě zřetelně oddělených)
            s.uncertain = true;
          }
        }

        // 6) Převod vizuálního gridu (8×8) na standardní šachovou matici (řada 0 = 8. řada, sloupec 0 = a)
        const board = Array.from({ length: 8 }, () => Array(8).fill(""));
        const uncertain = Array.from({ length: 8 }, () => Array(8).fill(false));
        const infoGrid = Array.from({ length: 8 }, () => Array(8).fill(null));

        for (const s of sqInfo) {
          const br = piState.bottomColor === "w" ? s.r : 7 - s.r;
          const bc = piState.bottomColor === "w" ? s.c : 7 - s.c;
          infoGrid[br][bc] = s;
          if (s.occupied) {
            board[br][bc] = s.color + s.bestType;
            uncertain[br][bc] = s.uncertain;
          } else {
            board[br][bc] = "";
            uncertain[br][bc] = s.occConf < 0.22;
          }
        }

        // 7) Šachová pravidlová post-korekce:
        //    - Žádný pěšec na 1. nebo 8. řadě
        for (const r of [0, 7]) {
          for (let c = 0; c < 8; c++) {
            const p = board[r][c];
            if (p && p[1] === "P") {
              const info = infoGrid[r][c];
              if (info && info.scores) {
                const bestNonPawn = Object.entries(info.scores)
                  .filter(([t]) => t !== "P")
                  .sort((a, b) => b[1] - a[1])[0][0];
                board[r][c] = p[0] + bestNonPawn;
                uncertain[r][c] = true;
              }
            }
          }
        }

        //    - Přesně jeden bílý a jeden černý král
        for (const col of ["w", "b"]) {
          const kings = [];
          const allPieces = [];
          for (let r = 0; r < 8; r++) {
            for (let c = 0; c < 8; c++) {
              const p = board[r][c];
              if (p && p[0] === col) {
                const info = infoGrid[r][c];
                const kScore = info && info.scores ? info.scores.K : 0;
                allPieces.push({ r, c, kScore, info });
                if (p[1] === "K") kings.push({ r, c, kScore, info });
              }
            }
          }
          if (kings.length === 0 && allPieces.length > 0) {
            allPieces.sort((a, b) => b.kScore - a.kScore);
            const pick = allPieces[0];
            board[pick.r][pick.c] = col + "K";
            uncertain[pick.r][pick.c] = true;
          } else if (kings.length > 1) {
            kings.sort((a, b) => b.kScore - a.kScore);
            for (let i = 1; i < kings.length; i++) {
              const extra = kings[i];
              let repl = "Q";
              if (extra.info && extra.info.scores) {
                repl = Object.entries(extra.info.scores)
                  .filter(([t]) => t !== "K" && !(t === "P" && (extra.r === 0 || extra.r === 7)))
                  .sort((a, b) => b[1] - a[1])[0][0];
              }
              board[extra.r][extra.c] = col + repl;
              uncertain[extra.r][extra.c] = true;
            }
          }
        }

        piState.board = board;
        piState.uncertain = uncertain;

        // Spočítat výsledky pro zprávu uživateli
        let pieceCount = 0;
        let uncertainCount = 0;
        for (let r = 0; r < 8; r++) {
          for (let c = 0; c < 8; c++) {
            if (board[r][c]) pieceCount++;
            if (uncertain[r][c]) uncertainCount++;
          }
        }
        return { pieceCount, uncertainCount, effectiveMode };
      }

      /* ---- Synchronizace náhledů a editoru v kroku 3 ---- */
      function getOrientedDisplayCanvas() {
        // WarpedCanvas má vždy pohled shodný se zvoleným bottomColor; pokud uživatel
        // otočil editor o 180°, orientaci udržíme sjednocenou přímo v warpedCanvas.
        return warpedCanvas;
      }

      function syncWarpedPreviews() {
        const src = getOrientedDisplayCanvas();
        const pCtx = el.warpedPreview.getContext("2d");
        pCtx.clearRect(0, 0, WARP_SIZE, WARP_SIZE);
        pCtx.drawImage(src, 0, 0, WARP_SIZE, WARP_SIZE);
        // Jemná vodící mřížka na náhledu
        pCtx.strokeStyle = "rgba(158, 210, 101, 0.28)";
        pCtx.lineWidth = 1;
        for (let i = 1; i < 8; i++) {
          const pos = (i * WARP_SIZE) / 8;
          pCtx.beginPath(); pCtx.moveTo(pos, 0); pCtx.lineTo(pos, WARP_SIZE); pCtx.stroke();
          pCtx.beginPath(); pCtx.moveTo(0, pos); pCtx.lineTo(WARP_SIZE, pos); pCtx.stroke();
        }

        const oCtx = el.overlayCanvas.getContext("2d");
        oCtx.clearRect(0, 0, WARP_SIZE, WARP_SIZE);
        oCtx.drawImage(src, 0, 0, WARP_SIZE, WARP_SIZE);
        applyOverlayOpacity();
      }

      function applyOverlayOpacity() {
        const val = Math.max(0, Math.min(100, parseInt(el.overlaySlider.value, 10) || 0));
        el.overlayVal.textContent = `${val}%`;
        el.overlayCanvas.style.opacity = String(val / 100);
        // Přiměřeně zprůhlednit podklad polí editoru, aby pod nimi fotka prosvítala
        const bgAlpha = 1 - (val / 100) * 0.72;
        el.editorGrid.querySelectorAll(".pi-sq").forEach((sq) => {
          sq.style.backgroundColor = "";
          if (val > 0) {
            const isLight = sq.classList.contains("light");
            sq.style.backgroundColor = isLight
              ? `rgba(236, 217, 185, ${bgAlpha.toFixed(2)})`
              : `rgba(174, 130, 93, ${bgAlpha.toFixed(2)})`;
          }
        });
      }

      function runDetectionFlow(goToStep3) {
        if (!isConvexQuad(piState.corners)) {
          showToast("Rohy netvoří platný čtyřúhelník. Uprav prosím pořadí rohů 1–4.");
          return;
        }
        const ok = warpToCanvas(srcCanvas, piState.corners, warpedCanvas);
        if (!ok) {
          showToast("Nepodařilo se narovnat perspektivu obrázku.");
          return;
        }
        const res = analyzeWarpedBoard();
        if (res.effectiveMode === "screen") {
          el.detectSummary.textContent =
            `Režim 2D obrazovka: nalezeno ${res.pieceCount} figur` +
            (res.uncertainCount > 0 ? `, ${res.uncertainCount} polí doporučujeme zkontrolovat (žlutý rámeček).` : ". Zkontroluj prosím pozici a klikni Importovat.");
          // U screenshotu je fotka vedle sebe přehledná, jemné překrytí stačí
          el.overlaySlider.value = "18";
        } else {
          el.detectSummary.textContent =
            `Režim reálná deska seshora: nalezeno ${res.pieceCount} figur. ` +
            `U fyzických figurek seshora ověř typy přes posuvník překrytí a v případě potřeby je oprav kliknutím.`;
          el.overlaySlider.value = "42";
        }
        if (goToStep3) {
          setStep(3);
        } else {
          syncWarpedPreviews();
          renderEditorBoard();
          syncCastlingFromBoard();
          updateValidationAndFen();
        }
      }

      function setArStatus(message, isError) {
        syncArImportButton();
        arEl.status.textContent = message;
        arEl.status.className = "ar-status max-w-[min(92vw,620px)] rounded-lg border px-3 py-2 text-center text-[11px] font-semibold shadow-lg " +
          (isError
            ? "border-[#733d37] bg-[#251512]/95 text-[#ffb4ad]"
            : "border-[#3c372f] bg-[#171512]/95 text-[#e4ddcf]");
      }

      function syncArImportButton() {
        arEl.import.disabled = !arState.stableFen;
      }

      function setActiveMode(isAr) {
        arEl.engineMode.classList.toggle("btn-primary", !isAr);
        arEl.arMode.classList.toggle("btn-primary", isAr);
        arEl.engineMode.setAttribute("aria-pressed", String(!isAr));
        arEl.arMode.setAttribute("aria-pressed", String(isAr));
      }

      function syncArChoices() {
        piState.bottomColor = arState.bottomColor;
        piState.turn = arState.turn;
        el.orientW.classList.toggle("active", arState.bottomColor === "w");
        el.orientB.classList.toggle("active", arState.bottomColor === "b");
        el.turnW.classList.toggle("active", arState.turn === "w");
        el.turnB.classList.toggle("active", arState.turn === "b");
        document.querySelectorAll("[data-ar-bottom]").forEach((option) => {
          option.classList.toggle("active", option.dataset.arBottom === arState.bottomColor);
        });
        document.querySelectorAll("[data-ar-turn]").forEach((option) => {
          option.classList.toggle("active", option.dataset.arTurn === arState.turn);
        });
      }

      function closeArMode() {
        arState.active = false;
        if (arState.frameHandle) cancelAnimationFrame(arState.frameHandle);
        arState.frameHandle = 0;
        if (arState.stream) {
          arState.stream.getTracks().forEach((track) => track.stop());
          arState.stream = null;
        }
        arEl.video.pause();
        arEl.video.srcObject = null;
        if (arState.worker) {
          arState.worker.onmessage = null;
          arState.worker.onerror = null;
          arState.worker.terminate();
          arState.worker = null;
        }
        arState.searchingFen = "";
        arState.requestedFen = "";
        arState.stableFen = "";
        arState.stablePieceCount = 0;
        arState.candidateFen = "";
        arState.candidateCount = 0;
        arState.bestMove = "";
        arState.completedFen = "";
        arState.completedMove = "";
        arState.corners = null;
        arState.manualCorners = false;
        arState.dragCorner = -1;
        arState.dragPointerId = null;
        arState.trackingLost = false;
        arState.trackedCorners = null;
        arState.trackedAnchors = null;
        arState.trackGray = null;
        arState.lastTrackedVideoTime = -1;
        arState.lastOverlayAt = 0;
        arState.validationEngine = null;
        syncArImportButton();
        arEl.overlay.replaceChildren();
        arEl.panel.classList.add("hidden");
        setActiveMode(false);
      }

      async function openArMode() {
        if (arState.active) return;
        if (!el.modal.classList.contains("hidden")) closeModal();
        arState.bottomColor = piState.bottomColor;
        arState.turn = piState.turn;
        syncArChoices();
        arEl.panel.classList.remove("hidden");
        setActiveMode(true);
        setArStatus("Spouštím kameru…", false);

        if (!navigator.mediaDevices || !navigator.mediaDevices.getUserMedia) {
          setArStatus("Kamera není dostupná. Otevři stránku přes HTTPS nebo localhost a povol přístup ke kameře.", true);
          return;
        }

        try {
          const stream = await navigator.mediaDevices.getUserMedia({
            video: {
              facingMode: { ideal: "environment" },
              width: { ideal: 1280 },
              height: { ideal: 1280 },
            },
            audio: false,
          });
          if (arEl.panel.classList.contains("hidden")) {
            stream.getTracks().forEach((track) => track.stop());
            return;
          }
          arState.stream = stream;
          arEl.video.srcObject = stream;
          await arEl.video.play();
          arState.active = true;
          resizeArFrame();
          arState.frameHandle = requestAnimationFrame(arFrameLoop);
        } catch (err) {
          arState.active = false;
          if (arState.stream) {
            arState.stream.getTracks().forEach((track) => track.stop());
            arState.stream = null;
          }
          arEl.video.srcObject = null;
          setArStatus("Kameru se nepodařilo spustit. Povol přístup ke kameře a zkus režim AR znovu.", true);
        }
      }

      function resizeArFrame() {
        if (!arEl.video.videoWidth || !arEl.video.videoHeight) return;
        const rect = arEl.stage.getBoundingClientRect();
        const scale = Math.min(rect.width / arEl.video.videoWidth, rect.height / arEl.video.videoHeight);
        if (!Number.isFinite(scale) || scale <= 0) return;
        arEl.frame.style.width = `${Math.round(arEl.video.videoWidth * scale)}px`;
        arEl.frame.style.height = `${Math.round(arEl.video.videoHeight * scale)}px`;
      }

      function trackArCorner(previous, current, width, height, point) {
        const patchRadius = 5;
        const searchRadius = 8;
        const centerX = Math.round(point.x);
        const centerY = Math.round(point.y);
        if (centerX < patchRadius || centerY < patchRadius ||
            centerX >= width - patchRadius || centerY >= height - patchRadius) return null;

        const template = [];
        let sumA = 0;
        let sumAA = 0;
        for (let dy = -patchRadius; dy <= patchRadius; dy++) {
          for (let dx = -patchRadius; dx <= patchRadius; dx++) {
            const value = previous[(centerY + dy) * width + centerX + dx];
            template.push(value);
            sumA += value;
            sumAA += value * value;
          }
        }
        const count = template.length;
        const varianceA = sumAA - sumA * sumA / count;
        if (varianceA < 1200) return null;

        let best = null;
        let bestCorrelation = 0.42;
        const minX = Math.max(patchRadius, centerX - searchRadius);
        const maxX = Math.min(width - patchRadius - 1, centerX + searchRadius);
        const minY = Math.max(patchRadius, centerY - searchRadius);
        const maxY = Math.min(height - patchRadius - 1, centerY + searchRadius);
        for (let y = minY; y <= maxY; y++) {
          for (let x = minX; x <= maxX; x++) {
            let sumB = 0;
            let sumBB = 0;
            let sumAB = 0;
            let index = 0;
            for (let dy = -patchRadius; dy <= patchRadius; dy++) {
              const row = (y + dy) * width;
              for (let dx = -patchRadius; dx <= patchRadius; dx++) {
                const value = current[row + x + dx];
                const source = template[index++];
                sumB += value;
                sumBB += value * value;
                sumAB += source * value;
              }
            }
            const varianceB = sumBB - sumB * sumB / count;
            if (varianceB < 1200) continue;
            const covariance = sumAB - sumA * sumB / count;
            const correlation = covariance / Math.sqrt(varianceA * varianceB);
            if (correlation > bestCorrelation) {
              bestCorrelation = correlation;
              best = { x, y };
            }
          }
        }
        return best;
      }

      function syncArTrackCorners() {
        if (!arState.corners || !arTrackCanvas.width || !arSourceCanvas.width) {
          arState.trackedCorners = null;
          arState.trackedAnchors = null;
          return;
        }
        const scaleX = arTrackCanvas.width / arSourceCanvas.width;
        const scaleY = arTrackCanvas.height / arSourceCanvas.height;
        arState.trackedCorners = arState.corners.map((point) => ({
          x: point.x * scaleX,
          y: point.y * scaleY,
        }));
        const H = computeHomography(arState.trackedCorners);
        if (!H) {
          arState.trackedCorners = null;
          arState.trackedAnchors = null;
          arState.trackingLost = true;
          return;
        }
        arState.trackedAnchors = [
          applyHomography(H, 1 / 8, 1 / 8),
          applyHomography(H, 7 / 8, 1 / 8),
          applyHomography(H, 7 / 8, 7 / 8),
          applyHomography(H, 1 / 8, 7 / 8),
        ];
        arState.trackingLost = false;
      }

      function updateArTrackingFrame() {
        if (arEl.video.readyState < 2 || !arEl.video.videoWidth || !arEl.video.videoHeight) return;
        if (arState.manualCorners) return;
        if (arEl.video.currentTime === arState.lastTrackedVideoTime) return;

        const scale = Math.min(1, 320 / Math.max(arEl.video.videoWidth, arEl.video.videoHeight));
        const width = Math.max(64, Math.round(arEl.video.videoWidth * scale));
        const height = Math.max(64, Math.round(arEl.video.videoHeight * scale));
        if (arTrackCanvas.width !== width || arTrackCanvas.height !== height) {
          arTrackCanvas.width = width;
          arTrackCanvas.height = height;
          arState.trackGray = null;
          arState.trackedCorners = null;
          arState.trackedAnchors = null;
          arState.trackingLost = !!arState.corners;
        }

        arTrackCtx.drawImage(arEl.video, 0, 0, width, height);
        const rgba = arTrackCtx.getImageData(0, 0, width, height).data;
        const gray = new Uint8Array(width * height);
        for (let i = 0; i < gray.length; i++) {
          const p = i * 4;
          gray[i] = 0.299 * rgba[p] + 0.587 * rgba[p + 1] + 0.114 * rgba[p + 2];
        }
        arState.lastTrackedVideoTime = arEl.video.currentTime;

        if (!arState.trackGray) {
          arState.trackGray = gray;
          if (arState.corners && !arState.trackedAnchors) syncArTrackCorners();
          return;
        }
        if (!arState.trackedAnchors || arState.trackingLost) {
          arState.trackGray = gray;
          return;
        }

        const nextAnchors = arState.trackedAnchors.map((point) =>
          trackArCorner(arState.trackGray, gray, width, height, point)
        );
        if (nextAnchors.some((point) => !point) || !isConvexQuad(nextAnchors)) {
          arState.trackingLost = true;
          return;
        }

        const anchorArea = Math.abs(nextAnchors.reduce((sum, point, index) => {
          const next = nextAnchors[(index + 1) % 4];
          return sum + point.x * next.y - next.x * point.y;
        }, 0)) / 2;
        if (anchorArea < width * height * 0.02) {
          arState.trackingLost = true;
          return;
        }

        const anchorHomography = computeHomography(nextAnchors);
        if (!anchorHomography) {
          arState.trackingLost = true;
          return;
        }
        // Sledovací body leží v 1/8 a 7/8 desky, proto rohy extrapolujeme.
        const boardStart = -1 / 6;
        const boardEnd = 7 / 6;
        const nextCorners = [
          applyHomography(anchorHomography, boardStart, boardStart),
          applyHomography(anchorHomography, boardEnd, boardStart),
          applyHomography(anchorHomography, boardEnd, boardEnd),
          applyHomography(anchorHomography, boardStart, boardEnd),
        ];
        if (nextCorners.some((point) => !Number.isFinite(point.x) || !Number.isFinite(point.y)) ||
            !isConvexQuad(nextCorners)) {
          arState.trackingLost = true;
          return;
        }

        const quadArea = (points) => Math.abs(points.reduce((sum, point, index) => {
          const next = points[(index + 1) % points.length];
          return sum + point.x * next.y - next.x * point.y;
        }, 0)) / 2;
        const previousArea = quadArea(arState.trackedCorners);
        const nextArea = quadArea(nextCorners);
        if (!previousArea || nextArea < previousArea * 0.45 || nextArea > previousArea * 2.2 ||
            nextCorners.some((point) =>
              point.x < -width * 0.5 || point.y < -height * 0.5 ||
              point.x > width * 1.5 || point.y > height * 1.5
            )) {
          arState.trackingLost = true;
          return;
        }

        arState.trackedAnchors = nextAnchors;
        arState.trackedCorners = nextCorners;
        arState.trackGray = gray;
        const scaleX = arSourceCanvas.width / width;
        const scaleY = arSourceCanvas.height / height;
        arState.corners = nextCorners.map((point) => ({
          x: point.x * scaleX,
          y: point.y * scaleY,
        }));
      }

      function arFrameLoop(timestamp) {
        if (!arState.active) return;
        arState.frameHandle = requestAnimationFrame(arFrameLoop);
        if (arEl.video.readyState < 2) return;
        updateArTrackingFrame();
        if (arState.corners && timestamp - arState.lastOverlayAt >= 1000 / 60) {
          drawArOverlay();
          arState.lastOverlayAt = timestamp;
        }

        const scanInterval = arState.corners && arState.trackingLost ? 250 : 850;
        if (arState.scanning || timestamp - arState.lastScanAt < scanInterval) return;
        arState.lastScanAt = timestamp;
        arState.scanning = true;
        try {
          scanArBoard();
        } catch (err) {
          setArStatus(`Offline sken selhal: ${err && err.message ? err.message : "zkus upravit záběr"}`, true);
        } finally {
          arState.scanning = false;
        }
      }

      function buildArFen() {
        const rows = [];
        for (let r = 0; r < 8; r++) {
          let row = "";
          let empty = 0;
          for (let c = 0; c < 8; c++) {
            const piece = piState.board[r][c];
            if (!piece) {
              empty++;
            } else {
              if (empty) { row += empty; empty = 0; }
              row += KEY_TO_FEN[piece];
            }
          }
          if (empty) row += empty;
          rows.push(row);
        }
        return `${rows.join("/")} ${arState.turn} - - 0 1`;
      }

      function scanArBoard() {
        const maxDim = 720;
        const scale = Math.min(1, maxDim / Math.max(arEl.video.videoWidth, arEl.video.videoHeight));
        const width = Math.max(64, Math.round(arEl.video.videoWidth * scale));
        const height = Math.max(64, Math.round(arEl.video.videoHeight * scale));
        if (arSourceCanvas.width !== width || arSourceCanvas.height !== height) {
          arSourceCanvas.width = width;
          arSourceCanvas.height = height;
        }
        arSourceCtx.drawImage(arEl.video, 0, 0, width, height);

        if ((!arState.corners || arState.trackingLost) && !arState.manualCorners) {
          const detected = autoDetectBoardCorners(arSourceCanvas, true);
          if (!detected.autoFound) {
            arState.corners = null;
            arState.trackedCorners = null;
            arState.trackedAnchors = null;
            arState.requestedFen = "";
            arState.candidateFen = "";
            arState.candidateCount = 0;
            arState.stableFen = "";
            arState.bestMove = "";
            syncArImportButton();
            drawArOverlay();
            setArStatus("Šachovnici zatím nevidím. Zkus dostat celou desku do záběru a zlepšit světlo.", false);
            return;
          }

          arState.corners = detected.corners;
          syncArTrackCorners();
        }

        piState.bottomColor = arState.bottomColor;
        if (!warpToCanvas(arSourceCanvas, arState.corners, warpedCanvas)) {
          arState.trackingLost = !arState.manualCorners;
          arState.requestedFen = "";
          arState.candidateFen = "";
          arState.candidateCount = 0;
          arState.stableFen = "";
          arState.bestMove = "";
          syncArImportButton();
          drawArOverlay();
          setArStatus("Rohy desky jsou nejasné. Udrž celou desku v záběru a uprav úhel kamery.", false);
          return;
        }
        const result = analyzeWarpedBoard();
        drawArOverlay();

        const fen = buildArFen();
        if (!arState.validationEngine) arState.validationEngine = createChessEngine();
        if (!arState.validationEngine.loadFen(fen)) {
          arState.requestedFen = "";
          arState.candidateFen = "";
          arState.candidateCount = 0;
          arState.stableFen = "";
          arState.bestMove = "";
          syncArImportButton();
          drawArOverlay();
          setArStatus(`Našlo se ${result.pieceCount} figur, ale pozice není platná. Zkontroluj orientaci a tah.`, true);
          return;
        }

        if (fen !== arState.candidateFen) {
          arState.candidateFen = fen;
          arState.candidateCount = 1;
          arState.stableFen = "";
          arState.bestMove = "";
          syncArImportButton();
          drawArOverlay();
        } else {
          arState.candidateCount++;
        }

        if (arState.candidateCount < 2) {
          setArStatus(`Deska nalezena — rozpoznáno ${result.pieceCount} figur. Stabilizuji pozici…`, false);
          return;
        }

        arState.stableFen = fen;
        arState.stablePieceCount = result.pieceCount;
        const reviewHint = piState.detectedMode === "real" ? " · fyzické figurky raději ověř" : "";
        if (fen === arState.completedFen && arState.completedMove) {
          arState.bestMove = arState.completedMove;
          drawArOverlay();
          setArStatus(`Nejlepší tah: ${arState.completedMove.slice(0, 2)} → ${arState.completedMove.slice(2, 4)} · ${result.pieceCount} figur${reviewHint}`, false);
        } else if (fen !== arState.requestedFen && !arState.searchingFen) {
          requestArSearch(fen, result.pieceCount);
        }
      }

      function requestArSearch(fen, pieceCount) {
        try {
          if (!arState.worker) {
            arState.worker = new Worker(ensureWorkerBlobUrl());
            arState.worker.onmessage = handleArWorkerMessage;
            arState.worker.onerror = () => {
              arState.searchingFen = "";
              arState.requestedFen = "";
              arState.worker.terminate();
              arState.worker = null;
              setArStatus("AR engine se zastavil. Zavři a znovu spusť režim AR.", true);
            };
          }
          arState.searchingFen = fen;
          arState.requestedFen = fen;
          const reqId = ++arState.searchId;
          arState.worker.postMessage({
            type: "search",
            reqId,
            purpose: "hint",
            startFen: fen,
            movesUci: [],
            depth: 8,
            timeLimitMs: 2200,
            useBook: false,
          });
          setArStatus(`Deska nalezena — ${pieceCount} figur. Počítám nejlepší tah…`, false);
        } catch (err) {
          arState.searchingFen = "";
          arState.requestedFen = "";
          setArStatus("AR engine se nepodařilo spustit. Tento prohlížeč musí podporovat Web Worker.", true);
        }
      }

      function handleArWorkerMessage(ev) {
        const msg = ev.data;
        if (!msg || msg.reqId !== arState.searchId) return;
        if (msg.type === "progress") {
          const progress = msg.data;
          if (arState.searchingFen === arState.stableFen && progress && progress.bestMoveUci) {
            arState.bestMove = progress.bestMoveUci;
            drawArOverlay();
            setArStatus(`Průběžný nejlepší tah: ${progress.bestMoveUci.slice(0, 2)} → ${progress.bestMoveUci.slice(2, 4)} · hloubka ${progress.depth}`, false);
          }
          return;
        }
        const searchedFen = arState.searchingFen;
        arState.searchingFen = "";

        if (msg.type === "error") {
          arState.requestedFen = "";
          setArStatus("Engine nedokázal analyzovat rozpoznanou pozici. Zkontroluj figurky.", true);
        } else if (msg.type === "done" && msg.data && msg.data.bestMoveUci && searchedFen === arState.stableFen) {
          arState.bestMove = msg.data.bestMoveUci;
          arState.completedFen = searchedFen;
          arState.completedMove = msg.data.bestMoveUci;
          drawArOverlay();
          const reviewHint = piState.detectedMode === "real" ? " · ověř rozpoznání figurek" : "";
          setArStatus(`Nejlepší tah: ${msg.data.bestMoveUci.slice(0, 2)} → ${msg.data.bestMoveUci.slice(2, 4)} · hloubka ${msg.data.depth}${reviewHint}`, false);
        } else if (msg.type === "done" && searchedFen === arState.stableFen) {
          setArStatus("Engine nenašel legální tah. Zkontroluj pozici nebo stranu na tahu.", true);
        }

        if (arState.stableFen && arState.stableFen !== searchedFen && !arState.searchingFen) {
          requestArSearch(arState.stableFen, arState.stablePieceCount);
        }
      }

      function drawArOverlay() {
        const svg = arEl.overlay;
        svg.replaceChildren();
        if (!arState.corners || arState.trackingLost || !arSourceCanvas.width || !arSourceCanvas.height) return;
        const width = arSourceCanvas.width;
        const height = arSourceCanvas.height;
        const H = computeHomography(arState.corners);
        if (!H) return;
        svg.setAttribute("viewBox", `0 0 ${width} ${height}`);
        const ns = "http://www.w3.org/2000/svg";
        const make = (tag, attrs) => {
          const node = document.createElementNS(ns, tag);
          Object.entries(attrs).forEach(([key, value]) => node.setAttribute(key, String(value)));
          return node;
        };
        const pathFrom = (points, close) =>
          points.map((p, i) => `${i === 0 ? "M" : "L"} ${p.x} ${p.y}`).join(" ") + (close ? " Z" : "");
        const lineWidth = Math.max(2, Math.min(width, height) / 280);

        const boardPath = make("path", {
          d: pathFrom(arState.corners, true),
          fill: "rgba(142,196,85,0.08)",
          stroke: "#a8eb68",
          "stroke-width": lineWidth * 2,
          "stroke-linejoin": "round",
          "pointer-events": "none",
        });
        boardPath.style.filter = "drop-shadow(0 0 5px rgba(158,210,101,.85))";
        svg.appendChild(boardPath);

        const grid = make("g", {
          fill: "none",
          stroke: "rgba(207,255,166,0.66)",
          "stroke-width": lineWidth,
          "pointer-events": "none",
        });
        for (let i = 1; i < 8; i++) {
          const t = i / 8;
          const verticalA = applyHomography(H, t, 0);
          const verticalB = applyHomography(H, t, 1);
          const horizontalA = applyHomography(H, 0, t);
          const horizontalB = applyHomography(H, 1, t);
          grid.appendChild(make("line", { x1: verticalA.x, y1: verticalA.y, x2: verticalB.x, y2: verticalB.y }));
          grid.appendChild(make("line", { x1: horizontalA.x, y1: horizontalA.y, x2: horizontalB.x, y2: horizontalB.y }));
        }
        svg.appendChild(grid);

        const cornerDots = make("g", {
          fill: "#f5c451",
          stroke: "#171512",
          "stroke-width": lineWidth,
          "pointer-events": "none",
        });
        arState.corners.forEach((point) => cornerDots.appendChild(make("circle", {
          cx: point.x,
          cy: point.y,
          r: lineWidth * 3,
        })));
        svg.appendChild(cornerDots);
        const handleRadius = Math.max(16, Math.min(width, height) / 28);
        arState.corners.forEach((point, index) => {
          const handle = make("circle", {
            cx: point.x,
            cy: point.y,
            r: handleRadius,
            fill: "transparent",
            "pointer-events": "all",
            "data-ar-corner": index,
            "aria-label": `Přetáhnout roh ${index + 1} šachovnice`,
          });
          handle.style.cursor = "grab";
          svg.appendChild(handle);
        });

        if (!arState.bestMove || arState.bestMove.length < 4) return;
        const fileFrom = "abcdefgh".indexOf(arState.bestMove[0]);
        const rankFrom = Number(arState.bestMove[1]);
        const fileTo = "abcdefgh".indexOf(arState.bestMove[2]);
        const rankTo = Number(arState.bestMove[3]);
        if (fileFrom < 0 || fileTo < 0 || rankFrom < 1 || rankFrom > 8 || rankTo < 1 || rankTo > 8) return;
        const pointFor = (file, rank) => {
          const col = arState.bottomColor === "w" ? file : 7 - file;
          const row = arState.bottomColor === "w" ? 8 - rank : rank - 1;
          return applyHomography(H, (col + 0.5) / 8, (row + 0.5) / 8);
        };
        const from = pointFor(fileFrom, rankFrom);
        const to = pointFor(fileTo, rankTo);
        const targetCol = arState.bottomColor === "w" ? fileTo : 7 - fileTo;
        const targetRow = arState.bottomColor === "w" ? 8 - rankTo : rankTo - 1;
        const targetPath = make("path", {
          d: pathFrom([
            applyHomography(H, targetCol / 8, targetRow / 8),
            applyHomography(H, (targetCol + 1) / 8, targetRow / 8),
            applyHomography(H, (targetCol + 1) / 8, (targetRow + 1) / 8),
            applyHomography(H, targetCol / 8, (targetRow + 1) / 8),
          ], true),
          fill: "rgba(255,209,92,0.24)",
          stroke: "#ffd15c",
          "stroke-width": lineWidth,
          "pointer-events": "none",
        });
        svg.appendChild(targetPath);
        const defs = make("defs", {});
        const marker = make("marker", {
          id: "ar-arrowhead",
          viewBox: "0 0 10 10",
          refX: 8,
          refY: 5,
          markerWidth: 2.4,
          markerHeight: 2.4,
          orient: "auto",
        });
        marker.appendChild(make("path", { d: "M 0 0 L 10 5 L 0 10 z", fill: "#ffd15c" }));
        defs.appendChild(marker);
        svg.appendChild(defs);
        const arrow = make("line", {
          x1: from.x,
          y1: from.y,
          x2: to.x,
          y2: to.y,
          stroke: "#ffd15c",
          "stroke-width": Math.max(7, Math.min(width, height) / 38),
          "stroke-linecap": "round",
          "marker-end": "url(#ar-arrowhead)",
          "pointer-events": "none",
        });
        arrow.style.filter = "drop-shadow(0 0 8px rgba(0,0,0,.95))";
        svg.appendChild(arrow);
        svg.appendChild(make("circle", {
          cx: from.x,
          cy: from.y,
          r: lineWidth * 2.4,
          fill: "#ffd15c",
          stroke: "#171512",
          "stroke-width": lineWidth,
          "pointer-events": "none",
        }));
      }

      function buildPalette() {
        el.paletteWhite.innerHTML = "";
        el.paletteBlack.innerHTML = "";
        const makeBtn = (key) => {
          const btn = document.createElement("button");
          btn.type = "button";
          btn.className = "pi-palette-btn" + (piState.brush === key ? " active" : "");
          btn.dataset.key = key;
          btn.title = PIECE_LABELS[key];
          btn.innerHTML = PIECE_SVGS[key];
          btn.addEventListener("click", () => selectBrush(key));
          return btn;
        };
        WHITE_KEYS.forEach((k) => el.paletteWhite.appendChild(makeBtn(k)));
        BLACK_KEYS.forEach((k) => el.paletteBlack.appendChild(makeBtn(k)));
      }

      function selectBrush(key) {
        piState.brush = key;
        el.brushLabel.textContent = PIECE_LABELS[key] || "Vymazat pole";
        el.modal.querySelectorAll(".pi-palette-btn").forEach((b) => {
          b.classList.toggle("active", b.dataset.key === key);
        });
        el.brushErase.classList.toggle("active", key === "");
      }

      function renderEditorBoard() {
        el.editorGrid.innerHTML = "";
        const files = "abcdefgh";
        const flipView = piState.bottomColor === "b";

        for (let dr = 0; dr < 8; dr++) {
          for (let dc = 0; dc < 8; dc++) {
            const r = flipView ? 7 - dr : dr;
            const c = flipView ? 7 - dc : dc;
            const isLight = (r + c) % 2 === 0;
            const key = piState.board[r][c];
            const isUnc = piState.uncertain[r][c];

            const sq = document.createElement("div");
            sq.className = "pi-sq " + (isLight ? "light" : "dark") + (isUnc ? " uncertain" : "");
            sq.title = `${files[c]}${8 - r}${key ? " — " + PIECE_LABELS[key] : ""}`;

            if (dc === 0) {
              const lr = document.createElement("span");
              lr.className = "pi-sq-coord-r";
              lr.textContent = String(8 - r);
              sq.appendChild(lr);
            }
            if (dr === 7) {
              const lf = document.createElement("span");
              lf.className = "pi-sq-coord-f";
              lf.textContent = files[c];
              sq.appendChild(lf);
            }
            if (key) {
              const pw = document.createElement("div");
              pw.className = "pi-sq-piece";
              pw.innerHTML = PIECE_SVGS[key];
              sq.appendChild(pw);
            }
            if (isUnc) {
              const b = document.createElement("span");
              b.className = "pi-sq-badge";
              b.textContent = "?";
              sq.appendChild(b);
            }

            sq.addEventListener("click", () => {
              if (piState.brush === "") {
                piState.board[r][c] = "";
              } else if (piState.board[r][c] === piState.brush) {
                // Rychlé přepnutí: kliknutí stejnou figurou ji smaže
                piState.board[r][c] = "";
              } else {
                piState.board[r][c] = piState.brush;
              }
              piState.uncertain[r][c] = false;
              renderEditorBoard();
              syncCastlingFromBoard();
              updateValidationAndFen();
            });

            el.editorGrid.appendChild(sq);
          }
        }
        applyOverlayOpacity();
      }

      function rotateEditor180() {
        // Otočení matice figurek i narovnaného obrázku o 180° (zachová soulad překrytí)
        const nb = Array.from({ length: 8 }, () => Array(8).fill(""));
        const nu = Array.from({ length: 8 }, () => Array(8).fill(false));
        for (let r = 0; r < 8; r++) {
          for (let c = 0; c < 8; c++) {
            nb[7 - r][7 - c] = piState.board[r][c];
            nu[7 - r][7 - c] = piState.uncertain[r][c];
          }
        }
        piState.board = nb;
        piState.uncertain = nu;

        const tmp = document.createElement("canvas");
        tmp.width = WARP_SIZE; tmp.height = WARP_SIZE;
        const tctx = tmp.getContext("2d");
        tctx.translate(WARP_SIZE / 2, WARP_SIZE / 2);
        tctx.rotate(Math.PI);
        tctx.drawImage(warpedCanvas, -WARP_SIZE / 2, -WARP_SIZE / 2);
        warpedCtx.clearRect(0, 0, WARP_SIZE, WARP_SIZE);
        warpedCtx.drawImage(tmp, 0, 0);

        syncWarpedPreviews();
        renderEditorBoard();
        syncCastlingFromBoard();
        updateValidationAndFen();
      }

      function rotateEditor90CW() {
        const nb = Array.from({ length: 8 }, () => Array(8).fill(""));
        const nu = Array.from({ length: 8 }, () => Array(8).fill(false));
        for (let r = 0; r < 8; r++) {
          for (let c = 0; c < 8; c++) {
            nb[c][7 - r] = piState.board[r][c];
            nu[c][7 - r] = piState.uncertain[r][c];
          }
        }
        piState.board = nb;
        piState.uncertain = nu;

        const tmp = document.createElement("canvas");
        tmp.width = WARP_SIZE; tmp.height = WARP_SIZE;
        const tctx = tmp.getContext("2d");
        tctx.translate(WARP_SIZE / 2, WARP_SIZE / 2);
        tctx.rotate(Math.PI / 2);
        tctx.drawImage(warpedCanvas, -WARP_SIZE / 2, -WARP_SIZE / 2);
        warpedCtx.clearRect(0, 0, WARP_SIZE, WARP_SIZE);
        warpedCtx.drawImage(tmp, 0, 0);

        syncWarpedPreviews();
        renderEditorBoard();
        syncCastlingFromBoard();
        updateValidationAndFen();
      }

      function syncCastlingFromBoard() {
        const b = piState.board;
        const canK = b[7][4] === "wK" && b[7][7] === "wR";
        const canQ = b[7][4] === "wK" && b[7][0] === "wR";
        const cank = b[0][4] === "bK" && b[0][7] === "bR";
        const canq = b[0][4] === "bK" && b[0][0] === "bR";

        el.crK.disabled = !canK;
        el.crQ.disabled = !canQ;
        el.crk.disabled = !cank;
        el.crq.disabled = !canq;
        el.crK.checked = canK && piState.castling.K;
        el.crQ.checked = canQ && piState.castling.Q;
        el.crk.checked = cank && piState.castling.k;
        el.crq.checked = canq && piState.castling.q;
      }

      function buildEditorFen() {
        const rows = [];
        for (let r = 0; r < 8; r++) {
          let rowStr = "";
          let empty = 0;
          for (let c = 0; c < 8; c++) {
            const k = piState.board[r][c];
            if (!k) empty++;
            else {
              if (empty) { rowStr += empty; empty = 0; }
              rowStr += KEY_TO_FEN[k];
            }
          }
          if (empty) rowStr += empty;
          rows.push(rowStr);
        }
        let cr = "";
        if (!el.crK.disabled && el.crK.checked) cr += "K";
        if (!el.crQ.disabled && el.crQ.checked) cr += "Q";
        if (!el.crk.disabled && el.crk.checked) cr += "k";
        if (!el.crq.disabled && el.crq.checked) cr += "q";
        return `${rows.join("/")} ${piState.turn} ${cr || "-"} - 0 1`;
      }

      function validateEditorBoard() {
        let wK = 0, bK = 0, badPawns = 0;
        for (let r = 0; r < 8; r++) {
          for (let c = 0; c < 8; c++) {
            const p = piState.board[r][c];
            if (p === "wK") wK++;
            else if (p === "bK") bK++;
            else if ((p === "wP" || p === "bP") && (r === 0 || r === 7)) badPawns++;
          }
        }
        if (wK !== 1) return { ok: false, msg: `Na desce musí být právě 1 bílý král (teď: ${wK}).` };
        if (bK !== 1) return { ok: false, msg: `Na desce musí být právě 1 černý král (teď: ${bK}).` };
        if (badPawns > 0) return { ok: false, msg: "Pěšec nesmí stát na 1. ani 8. řadě." };

        const fen = buildEditorFen();
        const test = createChessEngine();
        if (!test.loadFen(fen)) return { ok: false, msg: "Pozici nelze převést na platný FEN." };

        const opp = piState.turn === "w" ? "b" : "w";
        if (test.isInCheck(opp)) {
          return {
            ok: false,
            msg: `Král soupeře (${opp === "w" ? "bílý" : "černý"}) už je v šachu — přepni tah nebo oprav figurky.`,
          };
        }

        const st = test.getGameStatus();
        if (st.state === "checkmate") {
          return { ok: true, warn: true, msg: `⚠ Pozice je už v šachmatu (vyhrál ${st.winner === "w" ? "bílý" : "černý"}).`, fen };
        }
        if (st.state === "stalemate") {
          return { ok: true, warn: true, msg: "⚠ Pozice je už v patu (remíza).", fen };
        }
        return { ok: true, warn: false, msg: "✓ Pozice je platná a připravena k importu", fen };
      }

      function updateValidationAndFen() {
        const fen = buildEditorFen();
        el.fenPreview.value = fen;
        const v = validateEditorBoard();
        el.validation.textContent = v.msg;
        el.validation.className = "text-[11px] font-semibold " + (
          !v.ok ? "text-[#f07a72]" : v.warn ? "text-[#f2c94c]" : "text-[#9ed265]"
        );
        el.btnImport.disabled = !v.ok;
        el.btnImportHint.disabled = !v.ok;
      }

      function setBoardFromFenPlacement(placement) {
        const rows = placement.trim().split("/");
        if (rows.length !== 8) return false;
        const nb = Array.from({ length: 8 }, () => Array(8).fill(""));
        for (let r = 0; r < 8; r++) {
          let c = 0;
          for (let i = 0; i < rows[r].length; i++) {
            const ch = rows[r][i];
            if (ch >= "1" && ch <= "8") {
              c += ch.charCodeAt(0) - 48;
            } else if (FEN_TO_KEY[ch] && c < 8) {
              nb[r][c] = FEN_TO_KEY[ch];
              c++;
            } else {
              return false;
            }
          }
          if (c !== 8) return false;
        }
        piState.board = nb;
        piState.uncertain = Array.from({ length: 8 }, () => Array(8).fill(false));
        return true;
      }

      /* ---- Finální import pozice do šachového enginu ---- */
      function syncModeAndSideButtons(mode, sideChoice) {
        document.querySelectorAll(".mode-btn").forEach((b) => {
          const active = b.dataset.mode === mode;
          b.className = "mode-btn rounded-lg py-1.5 text-xs font-bold transition " +
            (active ? "bg-[#312d27] text-white" : "text-[#9e978a] hover:text-white");
        });
        dom.sideRow.classList.toggle("hidden", mode !== "pvai");

        document.querySelectorAll(".side-btn").forEach((b) => {
          const active = b.dataset.side === sideChoice;
          b.classList.toggle("active-side", active);
          b.className = active
            ? "side-btn active-side px-3 py-1.5 rounded-lg text-xs font-bold bg-[#ece6da] text-[#171512] border border-white"
            : "side-btn px-3 py-1.5 rounded-lg text-xs font-bold bg-[#221f1b] text-[#d5cec2] border border-[#3c362e]";
        });
      }

      function importPosition(requestHint) {
        const v = validateEditorBoard();
        if (!v.ok) {
          showToast(v.msg);
          return;
        }
        const fen = v.fen;
        const choice = el.postMode.value;

        cancelSearch(false);
        if (choice === "pvai_w") {
          state.mode = "pvai";
          state.playerColor = "w";
          state.flipped = false;
          syncModeAndSideButtons("pvai", "w");
        } else if (choice === "pvai_b") {
          state.mode = "pvai";
          state.playerColor = "b";
          state.flipped = true;
          syncModeAndSideButtons("pvai", "b");
        } else if (choice === "pvp") {
          state.mode = "pvp";
          state.flipped = piState.bottomColor === "b";
          syncModeAndSideButtons("pvp", state.playerColor);
        }

        setWorkspaceTab("engine");
        closeModal();
        newGame(fen);
        showToast("Pozice úspěšně importována!");

        if (requestHint && state.gameStatus.state === "ongoing" && !state.thinking && isHumanTurn()) {
          setTimeout(() => {
            if (state.gameStatus.state === "ongoing" && !state.thinking && isHumanTurn()) {
              startSearch("hint");
            }
          }, 120);
        }
      }

      /* ---- Propojení všech událostí ---- */
      el.openBtn1.addEventListener("click", openModal);
      if (el.openBtn2) el.openBtn2.addEventListener("click", openModal);
      el.closeBtn.addEventListener("click", closeModal);
      function applyWorkspaceTab(tab) {
        const isAr = tab === "ar";
        const isEngine = tab === "engine";
        const isCompact = window.matchMedia("(max-width: 1279px)").matches;
        const boardPanel = document.getElementById("board-panel");
        const analysisPanel = document.getElementById("analysis-panel");
        const statusCard = document.getElementById("normal-sidebar").firstElementChild;

        document.body.dataset.workspaceView = tab;
        window.scrollTo(0, 0);
        document.getElementById("main-app-content").classList.toggle("workspace-ar-hidden", isAr);
        boardPanel.classList.toggle("workspace-section-hidden", !isEngine);
        analysisPanel.classList.toggle("workspace-section-hidden", !isEngine);
        statusCard.classList.toggle("workspace-status-hidden", !isEngine && tab !== "game");

        document.querySelectorAll(".dashboard-section").forEach((section) => {
          const isActiveSection = section.dataset.workspaceSection === tab;
          section.classList.toggle("workspace-section-hidden", !isActiveSection);
          section.open = isActiveSection || !isCompact;
        });

        if (isAr) {
          openArMode();
        } else {
          closeArMode();
        }

        document.querySelectorAll("[data-workspace-tab]").forEach((button) => {
          const isActiveTab = button.dataset.workspaceTab === tab;
          button.classList.toggle("btn-primary", isActiveTab);
          button.setAttribute("aria-pressed", String(isActiveTab));
        });
      }

      function setWorkspaceTab(tab) {
        if (document.body.dataset.workspaceView === tab) return;

        const prefersReducedMotion = window.matchMedia("(prefers-reduced-motion: reduce)").matches;
        if (!prefersReducedMotion && typeof document.startViewTransition === "function") {
          document.startViewTransition(() => applyWorkspaceTab(tab));
          return;
        }

        applyWorkspaceTab(tab);
        if (prefersReducedMotion) return;

        const activeScreen = tab === "ar"
          ? arEl.panel
          : document.getElementById("main-app-content");
        activeScreen.classList.remove("workspace-screen-entering");
        void activeScreen.offsetWidth;
        activeScreen.classList.add("workspace-screen-entering");
        const onAnimationEnd = (ev) => {
          if (ev.target !== activeScreen) return;
          activeScreen.classList.remove("workspace-screen-entering");
          activeScreen.removeEventListener("animationend", onAnimationEnd);
        };
        activeScreen.addEventListener("animationend", onAnimationEnd);
      }

      document.querySelectorAll("[data-workspace-tab]").forEach((button) => {
        button.addEventListener("click", () => setWorkspaceTab(button.dataset.workspaceTab));
      });
      arEl.close.addEventListener("click", () => setWorkspaceTab("engine"));
      window.addEventListener("resize", () => {
        if (arState.active) resizeArFrame();
      });
      setWorkspaceTab(document.body.dataset.workspaceView || "engine");
      arEl.overlay.addEventListener("pointerdown", (ev) => {
        if (!arState.active || ev.button !== 0 || !ev.target || typeof ev.target.closest !== "function") return;
        const handle = ev.target.closest("[data-ar-corner]");
        if (!handle) return;
        const index = Number(handle.getAttribute("data-ar-corner"));
        if (!Number.isInteger(index) || index < 0 || index >= 4) return;

        arState.manualCorners = true;
        arState.trackingLost = false;
        arState.dragCorner = index;
        arState.dragPointerId = ev.pointerId;
        arState.candidateFen = "";
        arState.candidateCount = 0;
        arState.stableFen = "";
        arState.requestedFen = "";
        arState.bestMove = "";
        syncArImportButton();
        drawArOverlay();
        arEl.overlay.setPointerCapture(ev.pointerId);
        arEl.overlay.style.cursor = "grabbing";
        setArStatus("Upravuješ roh desky — po puštění znovu ověřím pozici.", false);
        ev.preventDefault();
      });
      arEl.overlay.addEventListener("pointermove", (ev) => {
        if (arState.dragPointerId !== ev.pointerId || arState.dragCorner < 0) return;
        const rect = arEl.overlay.getBoundingClientRect();
        if (!rect.width || !rect.height || !arSourceCanvas.width || !arSourceCanvas.height) return;
        const point = {
          x: Math.max(0, Math.min(arSourceCanvas.width - 1, (ev.clientX - rect.left) * arSourceCanvas.width / rect.width)),
          y: Math.max(0, Math.min(arSourceCanvas.height - 1, (ev.clientY - rect.top) * arSourceCanvas.height / rect.height)),
        };
        const corners = arState.corners.map((corner) => ({ x: corner.x, y: corner.y }));
        corners[arState.dragCorner] = point;
        if (!isConvexQuad(corners)) return;
        arState.corners = corners;
        drawArOverlay();
        ev.preventDefault();
      });
      const finishArCornerDrag = (ev) => {
        if (arState.dragPointerId !== ev.pointerId) return;
        arState.dragCorner = -1;
        arState.dragPointerId = null;
        arEl.overlay.style.cursor = "";
        arState.trackingLost = false;
        arState.lastScanAt = 0;
        setArStatus("Rohy upraveny — znovu rozpoznávám pozici…", false);
        ev.preventDefault();
      };
      arEl.overlay.addEventListener("pointerup", finishArCornerDrag);
      arEl.overlay.addEventListener("pointercancel", finishArCornerDrag);
      document.querySelectorAll("[data-ar-bottom]").forEach((btn) => {
        btn.addEventListener("click", () => {
          arState.bottomColor = btn.dataset.arBottom;
          syncArChoices();
          arState.candidateFen = "";
          arState.candidateCount = 0;
          arState.stableFen = "";
          arState.bestMove = "";
          syncArImportButton();
          drawArOverlay();
        });
      });
      document.querySelectorAll("[data-ar-turn]").forEach((btn) => {
        btn.addEventListener("click", () => {
          arState.turn = btn.dataset.arTurn;
          syncArChoices();
          arState.candidateFen = "";
          arState.candidateCount = 0;
          arState.stableFen = "";
          arState.bestMove = "";
          syncArImportButton();
          drawArOverlay();
        });
      });
      arEl.import.addEventListener("click", () => {
        const fen = arState.stableFen;
        if (!fen) return;
        const fields = fen.trim().split(/\s+/);
        if (fields.length < 4 || (fields[1] !== "w" && fields[1] !== "b")) {
          setArStatus("Pozici se nepodařilo bezpečně importovat.", true);
          return;
        }
        const validationEngine = createChessEngine();
        if (!validationEngine.loadFen(fen) || !setBoardFromFenPlacement(fields[0])) {
          arState.stableFen = "";
          syncArImportButton();
          setArStatus("Rozpoznanou pozici se nepodařilo bezpečně importovat. Zkus sken znovu.", true);
          return;
        }
        piState.turn = fields[1];
        piState.bottomColor = arState.bottomColor;
        piState.castling = {
          K: fields[2].includes("K"),
          Q: fields[2].includes("Q"),
          k: fields[2].includes("k"),
          q: fields[2].includes("q"),
        };
        syncCastlingFromBoard();
        closeArMode();
        importPosition(false);
      });
      el.modal.addEventListener("click", (ev) => {
        if (ev.target === el.modal) closeModal();
      });

      el.btnCameraFile.addEventListener("click", () => {
        el.inputCamera.value = "";
        el.inputCamera.click();
      });
      el.btnUpload.addEventListener("click", () => {
        el.inputFile.value = "";
        el.inputFile.click();
      });
      el.inputCamera.addEventListener("change", (ev) => {
        if (ev.target.files && ev.target.files[0]) handleImageFile(ev.target.files[0]);
      });
      el.inputFile.addEventListener("change", (ev) => {
        if (ev.target.files && ev.target.files[0]) handleImageFile(ev.target.files[0]);
      });

      el.btnWebcam.addEventListener("click", startWebcam);
      el.btnWebcamStop.addEventListener("click", stopWebcam);
      el.btnWebcamSwitch.addEventListener("click", () => {
        piState.facingMode = piState.facingMode === "environment" ? "user" : "environment";
        startWebcam();
      });
      el.btnSnap.addEventListener("click", () => {
        if (!el.video.videoWidth || !el.video.videoHeight) {
          showToast("Kamera se ještě spouští, zkus to za okamžik.");
          return;
        }
        const snap = document.createElement("canvas");
        snap.width = el.video.videoWidth;
        snap.height = el.video.videoHeight;
        snap.getContext("2d").drawImage(el.video, 0, 0);
        stopWebcam();
        setSourceFromDrawable(snap, snap.width, snap.height);
      });

      el.btnPaste.addEventListener("click", async () => {
        if (navigator.clipboard && navigator.clipboard.read) {
          try {
            const items = await navigator.clipboard.read();
            for (const item of items) {
              const imgType = item.types.find((t) => t.startsWith("image/"));
              if (imgType) {
                const blob = await item.getType(imgType);
                handleImageFile(blob);
                return;
              }
            }
            showToast("Ve schránce není žádný obrázek. Pořiď screenshot a stiskni Ctrl+V.");
          } catch (err) {
            showToast("Prohlížeč blokuje čtení schránky — stiskni jednoduše Ctrl+V (Cmd+V).");
          }
        } else {
          showToast("Pro vložení screenshotu ze schránky stiskni Ctrl+V (Cmd+V).");
        }
      });

      // Drag & drop obrázku na dropzone
      ["dragenter", "dragover"].forEach((evName) => {
        el.dropzone.addEventListener(evName, (ev) => {
          ev.preventDefault();
          el.dropzone.classList.add("drag-active");
        });
      });
      ["dragleave", "drop"].forEach((evName) => {
        el.dropzone.addEventListener(evName, (ev) => {
          ev.preventDefault();
          el.dropzone.classList.remove("drag-active");
        });
      });
      el.dropzone.addEventListener("drop", (ev) => {
        const file = ev.dataTransfer && ev.dataTransfer.files && ev.dataTransfer.files[0];
        if (file) handleImageFile(file);
      });

      // Vložení screenshotu přes Ctrl+V kdykoli je otevřený importovací modal
      document.addEventListener("paste", (ev) => {
        if (el.modal.classList.contains("hidden")) return;
        const items = ev.clipboardData && ev.clipboardData.items;
        if (!items) return;
        for (let i = 0; i < items.length; i++) {
          if (items[i].type && items[i].type.startsWith("image/")) {
            const blob = items[i].getAsFile();
            if (blob) {
              ev.preventDefault();
              handleImageFile(blob);
              return;
            }
          }
        }
      });

      // Escape zavře modal
      document.addEventListener("keydown", (ev) => {
        if (ev.key === "Escape") {
          if (!arEl.panel.classList.contains("hidden")) closeArMode();
          if (!el.modal.classList.contains("hidden")) closeModal();
        }
      });

      // Tlačítka kroku 2
      el.btnAutodetect.addEventListener("click", () => {
        if (piState.srcW === 0) return;
        const det = autoDetectBoardCorners(srcCanvas);
        piState.corners = det.corners;
        drawAlignCanvas();
        showToast(det.autoFound ? "Rohy šachovnice znovu zaměřeny." : "Automatika si není jistá — dolaď rohy 1–4 ručně.");
      });
      el.btnFullRect.addEventListener("click", () => {
        if (piState.srcW === 0) return;
        const pad = 2;
        piState.corners = [
          { x: pad, y: pad },
          { x: piState.srcW - pad, y: pad },
          { x: piState.srcW - pad, y: piState.srcH - pad },
          { x: pad, y: piState.srcH - pad },
        ];
        drawAlignCanvas();
      });
      el.btnChangeImg.addEventListener("click", () => setStep(1));
      el.btnBack1.addEventListener("click", () => setStep(1));
      el.btnRot90Align.addEventListener("click", rotateSource90CW);

      el.orientW.addEventListener("click", () => {
        piState.bottomColor = "w";
        el.orientW.classList.add("active");
        el.orientB.classList.remove("active");
        drawAlignCanvas();
      });
      el.orientB.addEventListener("click", () => {
        piState.bottomColor = "b";
        el.orientB.classList.add("active");
        el.orientW.classList.remove("active");
        drawAlignCanvas();
      });

      document.querySelectorAll(".pi-src-mode").forEach((btn) => {
        btn.addEventListener("click", () => {
          piState.srcMode = btn.dataset.pimode;
          document.querySelectorAll(".pi-src-mode").forEach((b) => {
            b.classList.toggle("active", b.dataset.pimode === piState.srcMode);
          });
        });
      });

      el.btnDetect.addEventListener("click", () => runDetectionFlow(true));

      // Tlačítka kroku 3
      el.btnBack2.addEventListener("click", () => setStep(2));
      el.btnRerun.addEventListener("click", () => runDetectionFlow(false));

      el.overlaySlider.addEventListener("input", applyOverlayOpacity);

      // Rychlé podržení pro okamžité porovnání s čistou fotografií
      const startHold = (ev) => {
        ev.preventDefault();
        el.editorFrame.classList.add("pi-preview-hold");
      };
      const endHold = () => el.editorFrame.classList.remove("pi-preview-hold");
      el.btnHoldPhoto.addEventListener("pointerdown", startHold);
      el.btnHoldPhoto.addEventListener("pointerup", endHold);
      el.btnHoldPhoto.addEventListener("pointerleave", endHold);
      el.btnHoldPhoto.addEventListener("pointercancel", endHold);

      el.brushErase.addEventListener("click", () => selectBrush(""));
      el.btnFlipBoard.addEventListener("click", rotateEditor180);
      el.btnRot90Edit.addEventListener("click", rotateEditor90CW);
      el.btnClear.addEventListener("click", () => {
        piState.board = Array.from({ length: 8 }, () => Array(8).fill(""));
        piState.uncertain = Array.from({ length: 8 }, () => Array(8).fill(false));
        renderEditorBoard();
        syncCastlingFromBoard();
        updateValidationAndFen();
      });
      el.btnResetStart.addEventListener("click", () => {
        setBoardFromFenPlacement("rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR");
        piState.turn = "w";
        piState.castling = { K: true, Q: true, k: true, q: true };
        el.turnW.classList.add("active");
        el.turnB.classList.remove("active");
        renderEditorBoard();
        syncCastlingFromBoard();
        updateValidationAndFen();
      });

      el.turnW.addEventListener("click", () => {
        piState.turn = "w";
        el.turnW.classList.add("active");
        el.turnB.classList.remove("active");
        updateValidationAndFen();
      });
      el.turnB.addEventListener("click", () => {
        piState.turn = "b";
        el.turnB.classList.add("active");
        el.turnW.classList.remove("active");
        updateValidationAndFen();
      });

      [
        ["K", el.crK], ["Q", el.crQ], ["k", el.crk], ["q", el.crq],
      ].forEach(([flag, chk]) => {
        chk.addEventListener("change", () => {
          piState.castling[flag] = chk.checked;
          updateValidationAndFen();
        });
      });

      el.btnImport.addEventListener("click", () => importPosition(false));
      el.btnImportHint.addEventListener("click", () => importPosition(true));

      // Inicializace palety figurek
      buildPalette();
      selectBrush("wP");
    })();
