;; Written by Rienzo.

;; CNF-SAT solver using a DPLL algorithm.

;; Released under CC0.

(use-modules (srfi srfi-1))

(define (clause . literals) literals)
(define (cnf . clauses) clauses)

(define (test)
  (let* ((formula (cnf
                   '(1 2 3)
                   '(-1 2 4)
                   '(1 -2 5)
                   '(-3 4 5)
                   '(2 -4 6)
                   '(-2 3 -5)
                   '(1 6 -7)
                   '(-1 -6 7)
                   '(3 5 7)
                   '(-3 -5 -7)
                   '(4 6 7)
                   '(-4 -6 -7)
                   '(2 5 6)
                   '(-2 -5 -6)
                   '(1 3 7)
                   '(-1 -3 -7)))
         (result (dpll formula '())))
    (display result)
    (newline)))

(define (dpll cnf ass)
  (let ((res (simplify cnf ass)))
    (cond
      ((eq? res 'UNSAT) 'UNSAT)
      ((any null? res) 'UNSAT)
      ((null? res) 'SAT)
      (#t (let ((res (tot-elim res)))
            (cond
              ((any null? res) 'UNSAT)
              ((null? res) 'SAT)
              (#t (let ((res (ple res ass)))
                    (cond
                      ((any null? (car res)) 'UNSAT)
                      ((null? (car res)) 'SAT)
                      (#t (let ((res (bcp (car res) (cdr res))))
                            (cond
                              ((eq? res 'UNSAT) 'UNSAT)
                              ((any null? (car res)) 'UNSAT)
                              ((null? (car res)) 'SAT)
                              (#t (let ((ulit (get-unassigned (car res) (cdr res))))
                                    (if (not ulit)
                                        (cdr res)
                                        (let ((try (dpll (car res) (cons (cons ulit #t) (cdr res)))))
                                          (if (eq? try 'UNSAT)
                                              (dpll (car res) (cons (cons ulit #f) (cdr res)))
                                              'SAT)))))))))))))))))

(define (get-unassigned cnf assignment)
  (let outer ((clauses cnf))
    (if (null? clauses)
        #f
        (let inner ((lits (car clauses)))
          (cond
            ((null? lits) (outer (cdr clauses)))
            ((not (assoc (abs (car lits)) assignment)) (abs (car lits)))
            (#t (inner (cdr lits))))))))

(define (simplify cnf assignment)
  (filter-map
   (lambda (c)
     (let loop ((rem c) (cleaned '()))
       (if (null? rem)
           cleaned
           (let ((v (assoc (abs (car rem)) assignment)))
             (if v
                 (if (eq? (positive? (car rem)) (cdr v))
                     #f
                     (loop (cdr rem) cleaned))
                 (loop (cdr rem) (cons (car rem) cleaned))))))) cnf))

(define (bcp cnf ass)
  (define (filter-clauses cnf new-cnf units)
    (cond ((null? cnf) (cons new-cnf units))
          ((eq? (length (car cnf)) 1)
           (filter-clauses (cdr cnf) new-cnf (cons (caar cnf) units)))
          (#t (filter-clauses (cdr cnf) (cons (car cnf) new-cnf) units))))
  (let ((res (filter-clauses cnf '() '())))
    (if (has-tot? (cdr res))
        'UNSAT
        (cons (car res)
              (fold (lambda (u a)
                      (cons
                       (cons (abs u) (positive? u))
                       a))
                    ass
                    (cdr res))))))

(define (ple cnf ass)
  (define (hash-values ht)
    (let ((vals '()))
      (hash-for-each (lambda (k v) (set! vals (cons v vals))) ht)
      vals))
  (let* ((flat (concatenate cnf))
         (seen-ht (make-hash-table))
         (pure-ht (make-hash-table)))
    (for-each
     (lambda (lit)
       (let ((var (abs lit)))
         (if (hash-ref seen-ht var #f)
             (when (not (= (hash-ref seen-ht var) lit))
               (hash-remove! pure-ht var))
             (begin
               (hash-set! seen-ht var lit)
               (hash-set! pure-ht var lit))))) flat)
    (let ((pure-lits (hash-values pure-ht)))
      (if (null? pure-lits)
          (cons cnf ass)
          (cons (filter (lambda (clause) (not (any (lambda (p) (member p clause)) pure-lits))) cnf)
                    (append (map (lambda (p) (cons (abs p) (positive? p))) pure-lits) ass))))))

(define (tot-elim cnf)
  (define (tot-elim-rec src res)
    (cond ((null? src) res)
          ((has-tot? (car src)) (tot-elim-rec (cdr src) res))
          (#t (tot-elim-rec (cdr src) (cons (car src) res)))))
  (tot-elim-rec cnf '()))

(define (has-tot? clause)
  (define (has-tot-rec rem)
    (cond ((null? rem) #f)
          ((member (- (car rem)) (cdr rem)) #t)
          (#t (has-tot-rec (cdr rem)))))
  (has-tot-rec clause))
