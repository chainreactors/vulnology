CREATE TABLE ledger(id INTEGER PRIMARY KEY, account INTEGER NOT NULL, amount INTEGER);
INSERT INTO ledger VALUES (1,7,3),(2,7,4),(3,8,5),(4,9,8);
CREATE VIEW balances AS SELECT * FROM ledger;
CREATE INDEX ledger_account ON ledger(account);
